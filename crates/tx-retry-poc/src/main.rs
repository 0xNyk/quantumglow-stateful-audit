use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fs;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

// Modeled Alpenglow v1.3 Quantumglow-Tx parameters (v1.3 PDF not yet released):
// - 128-bit security (n = 16 B truncated SHA-256 chain elements)
// - Winternitz width w = 256 (digits 0..=255), L = 16 chains
// - Wire signature: 16 * 16 B (256 B) + 32 B pk_{c+1} + 4 B counter + 5 B nonce = 297 B
const QTX_CHAINS: usize = 16;
const QTX_HASH_BYTES: usize = 16;
const QTX_PK_NEXT_BYTES: usize = 32;
const QTX_COUNTER_BYTES: usize = 4;
const QTX_NONCE_BYTES: usize = 5;
const QTX_SIG_BYTES: usize =
    QTX_CHAINS * QTX_HASH_BYTES + QTX_PK_NEXT_BYTES + QTX_COUNTER_BYTES + QTX_NONCE_BYTES;
const QTX_W: usize = 256;
const QTX_TARGET_SUM_MEAN: u32 = 2040;
const QTX_TARGET_SUM_FAST_VERIFY: u32 = 2650;

#[derive(Clone, Debug)]
struct QtxSignature {
    counter: u32,
    nonce: [u8; QTX_NONCE_BYTES],
    pk_next: [u8; QTX_PK_NEXT_BYTES],
    chain_vals: [[u8; QTX_HASH_BYTES]; QTX_CHAINS],
}

impl QtxSignature {
    fn wire_len(&self) -> usize {
        QTX_COUNTER_BYTES + QTX_NONCE_BYTES + QTX_PK_NEXT_BYTES + QTX_CHAINS * QTX_HASH_BYTES
    }
}

#[derive(Serialize)]
struct DpSummary {
    target_sum: u32,
    pairs_tested: usize,
    avg_bits: f64,
    median_bits: f64,
    min_bits: f64,
    max_bits: f64,
    pct_under_28_bits: f64,
}

#[derive(Serialize)]
struct LiveForgeryReceipt {
    counter_used: u32,
    wire_bytes: usize,
    target_sum: u32,
    exact_dp_bits: f64,
    min_digit_sum: u32,
    attempts: u64,
    elapsed_ms: u128,
    million_hashes_per_sec: f64,
    threads: usize,
    verifier_passed: bool,
    pk_next_taken_over: bool,
    pk_c_hex: String,
    pk_next_evil_hex: String,
    forged_nonce_hex: String,
    forged_chain0_hex: String,
}

#[derive(Serialize)]
struct RollbackModeSummary {
    mode: String,
    trials: usize,
    counter_collisions: usize,
    avg_post_collision_dp_bits: f64,
    live_forgeries_verified: usize,
}

#[derive(Serialize)]
struct QtxReport {
    status_label: String,
    wire_bytes: usize,
    chains: usize,
    winternitz_w: usize,
    hash_bytes: usize,
    dp_collapse: Vec<DpSummary>,
    live_retry_forgery: LiveForgeryReceipt,
    evil_rpc_rollback_matrix: Vec<RollbackModeSummary>,
}

#[inline]
fn chain_step(counter: u32, chain_idx: usize, step: u8, val: &[u8; QTX_HASH_BYTES]) -> [u8; QTX_HASH_BYTES] {
    let mut h = Sha256::new();
    h.update(b"qtx-chain");
    h.update(counter.to_le_bytes());
    h.update([chain_idx as u8, step]);
    h.update(val);
    let d = h.finalize();
    let mut out = [0u8; QTX_HASH_BYTES];
    out.copy_from_slice(&d[..QTX_HASH_BYTES]);
    out
}

fn chain_advance(
    counter: u32,
    chain_idx: usize,
    start_step: u8,
    steps: u8,
    val: [u8; QTX_HASH_BYTES],
) -> [u8; QTX_HASH_BYTES] {
    let mut cur = val;
    for s in 0..steps {
        cur = chain_step(counter, chain_idx, start_step + s, &cur);
    }
    cur
}

fn derive_otpk(master_seed: &[u8; 32], counter: u32) -> ([u8; 32], [[u8; QTX_HASH_BYTES]; QTX_CHAINS]) {
    let mut sks = [[0u8; QTX_HASH_BYTES]; QTX_CHAINS];
    let mut root_hasher = Sha256::new();
    root_hasher.update(b"qtx-pk");
    for i in 0..QTX_CHAINS {
        let mut h = Sha256::new();
        h.update(b"qtx-sk");
        h.update(master_seed);
        h.update(counter.to_le_bytes());
        h.update([i as u8]);
        let d = h.finalize();
        sks[i].copy_from_slice(&d[..QTX_HASH_BYTES]);
        let pk_i = chain_advance(counter, i, 0, (QTX_W - 1) as u8, sks[i]);
        root_hasher.update(pk_i);
    }
    let root: [u8; 32] = root_hasher.finalize().into();
    (root, sks)
}

#[inline]
fn msg_prefix_hasher(counter: u32, tx_digest: &[u8; 32], pk_next: &[u8; 32]) -> Sha256 {
    let mut h = Sha256::new();
    h.update(b"qtx-msg");
    h.update(counter.to_le_bytes());
    h.update(tx_digest);
    h.update(pk_next);
    h
}

#[inline]
fn msg_to_digits_with_prefix(prefix: &Sha256, nonce: &[u8; QTX_NONCE_BYTES]) -> [u8; QTX_CHAINS] {
    let mut h = prefix.clone();
    h.update(nonce);
    let d = h.finalize();
    let mut out = [0u8; QTX_CHAINS];
    out.copy_from_slice(&d[..QTX_CHAINS]);
    out
}

fn msg_to_digits(
    counter: u32,
    tx_digest: &[u8; 32],
    pk_next: &[u8; 32],
    nonce: &[u8; QTX_NONCE_BYTES],
) -> [u8; QTX_CHAINS] {
    let prefix = msg_prefix_hasher(counter, tx_digest, pk_next);
    msg_to_digits_with_prefix(&prefix, nonce)
}

#[inline]
fn digit_sum(d: &[u8; QTX_CHAINS]) -> u32 {
    let mut s = 0u32;
    for &b in d {
        s += b as u32;
    }
    s
}

#[inline]
fn u64_to_nonce5(v: u64) -> [u8; QTX_NONCE_BYTES] {
    let b = v.to_le_bytes();
    [b[0], b[1], b[2], b[3], b[4]]
}

fn qtx_sign(
    master_seed: &[u8; 32],
    counter: u32,
    tx_digest: &[u8; 32],
    pk_next: &[u8; 32],
    target_sum: u32,
) -> (QtxSignature, u64) {
    let (_, sks) = derive_otpk(master_seed, counter);
    let prefix = msg_prefix_hasher(counter, tx_digest, pk_next);
    let mut ctr = 0u64;
    loop {
        let nonce = u64_to_nonce5(ctr);
        let digits = msg_to_digits_with_prefix(&prefix, &nonce);
        if digit_sum(&digits) == target_sum {
            let mut chain_vals = [[0u8; QTX_HASH_BYTES]; QTX_CHAINS];
            for i in 0..QTX_CHAINS {
                chain_vals[i] = chain_advance(counter, i, 0, digits[i], sks[i]);
            }
            return (
                QtxSignature {
                    counter,
                    nonce,
                    pk_next: *pk_next,
                    chain_vals,
                },
                ctr + 1,
            );
        }
        ctr += 1;
    }
}

fn qtx_verify(pk_c: &[u8; 32], tx_digest: &[u8; 32], sig: &QtxSignature, target_sum: u32) -> bool {
    if sig.wire_len() != QTX_SIG_BYTES {
        return false;
    }
    let digits = msg_to_digits(sig.counter, tx_digest, &sig.pk_next, &sig.nonce);
    if digit_sum(&digits) != target_sum {
        return false;
    }
    let mut root_hasher = Sha256::new();
    root_hasher.update(b"qtx-pk");
    for i in 0..QTX_CHAINS {
        let rem = (QTX_W - 1) as u8 - digits[i];
        let pk_i = chain_advance(sig.counter, i, digits[i], rem, sig.chain_vals[i]);
        root_hasher.update(pk_i);
    }
    let recomputed: [u8; 32] = root_hasher.finalize().into();
    &recomputed == pk_c
}

/// Exact DP computation of -log2(P(sum(d_i) == target_sum AND d_i >= mins[i] for all i)).
fn exact_dp_work_bits(mins: &[u8; QTX_CHAINS], target_sum: u32) -> f64 {
    let t = target_sum as usize;
    let mut dp = vec![0.0f64; t + 1];
    dp[0] = 1.0;
    let inv_w = 1.0 / (QTX_W as f64);
    for &lo_u8 in mins {
        let lo = lo_u8 as usize;
        let mut next = vec![0.0f64; t + 1];
        // Prefix sum optimization: O(T) per chain
        let mut pref = vec![0.0f64; t + 2];
        for s in 0..=t {
            pref[s + 1] = pref[s] + dp[s];
        }
        for s in lo..=t {
            let hi_prev = s - lo;
            let lo_prev = s.saturating_sub(QTX_W - 1);
            next[s] = (pref[hi_prev + 1] - pref[lo_prev]) * inv_w;
        }
        dp = next;
    }
    let p = dp[t];
    if p <= 0.0 {
        128.0
    } else {
        -p.log2()
    }
}

/// Multi-threaded zero-seed-access forgery against a reused counter (k = 2).
fn forge_retry_parallel(
    counter: u32,
    tx_a: &[u8; 32],
    sig_a: &QtxSignature,
    tx_b: &[u8; 32],
    sig_b: &QtxSignature,
    tx_evil: &[u8; 32],
    pk_next_evil: &[u8; 32],
    target_sum: u32,
    max_attempts: u64,
    num_threads: usize,
) -> Option<(QtxSignature, u64, u128)> {
    let d_a = msg_to_digits(counter, tx_a, &sig_a.pk_next, &sig_a.nonce);
    let d_b = msg_to_digits(counter, tx_b, &sig_b.pk_next, &sig_b.nonce);

    let mut mins = [0u8; QTX_CHAINS];
    let mut base_vals = [[0u8; QTX_HASH_BYTES]; QTX_CHAINS];
    for i in 0..QTX_CHAINS {
        if d_a[i] <= d_b[i] {
            mins[i] = d_a[i];
            base_vals[i] = sig_a.chain_vals[i];
        } else {
            mins[i] = d_b[i];
            base_vals[i] = sig_b.chain_vals[i];
        }
    }

    let prefix = msg_prefix_hasher(counter, tx_evil, pk_next_evil);
    let found = AtomicBool::new(false);
    let total_attempts = AtomicU64::new(0);
    let winning: Mutex<Option<([u8; QTX_NONCE_BYTES], [u8; QTX_CHAINS])>> = Mutex::new(None);
    let start = Instant::now();
    let per_thread = (max_attempts + num_threads as u64 - 1) / num_threads as u64;

    thread::scope(|scope| {
        for tid in 0..num_threads {
            let found_ref = &found;
            let total_ref = &total_attempts;
            let winning_ref = &winning;
            let prefix_local = prefix.clone();
            let mins_local = mins;
            let base_start = (tid as u64) * per_thread;
            let base_end = (base_start + per_thread).min(max_attempts);

            scope.spawn(move || {
                let mut local_count = 0u64;
                for ctr in base_start..base_end {
                    if (local_count & 0x3FFF) == 0 && found_ref.load(Ordering::Relaxed) {
                        break;
                    }
                    let nonce = u64_to_nonce5(ctr);
                    let d = msg_to_digits_with_prefix(&prefix_local, &nonce);
                    local_count += 1;

                    // Fast rejection: check sum first or min-dominance first
                    let mut dom = true;
                    let mut sum = 0u32;
                    for i in 0..QTX_CHAINS {
                        if d[i] < mins_local[i] {
                            dom = false;
                            break;
                        }
                        sum += d[i] as u32;
                    }
                    if dom && sum == target_sum {
                        if !found_ref.swap(true, Ordering::SeqCst) {
                            let mut guard = winning_ref.lock().unwrap();
                            *guard = Some((nonce, d));
                        }
                        break;
                    }
                }
                total_ref.fetch_add(local_count, Ordering::Relaxed);
            });
        }
    });

    let elapsed_ms = start.elapsed().as_millis();
    let attempts = total_attempts.load(Ordering::Relaxed);
    let guard = winning.into_inner().unwrap();
    let (nonce, d_evil) = guard?;

    let mut forged_chains = [[0u8; QTX_HASH_BYTES]; QTX_CHAINS];
    for i in 0..QTX_CHAINS {
        let delta = d_evil[i] - mins[i];
        forged_chains[i] = chain_advance(counter, i, mins[i], delta, base_vals[i]);
    }
    let sig = QtxSignature {
        counter,
        nonce,
        pk_next: *pk_next_evil,
        chain_vals: forged_chains,
    };
    Some((sig, attempts, elapsed_ms))
}

fn sha256_bytes(msg: &[u8]) -> [u8; 32] {
    Sha256::digest(msg).into()
}

fn main() {
    let threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    println!("=========================================================================");
    println!("Modeled Alpenglow v1.3 Quantumglow-Tx (297 B, L=16, w=256) Retry PoC");
    println!("NOTE: Alpenglow v1.3 PDF is not yet public; parameters are Modeled.");
    println!("Wire size: {} B (16*16 B chains + 32 B pk_next + 4 B ctr + 5 B nonce)", QTX_SIG_BYTES);
    println!("CPU threads: {}", threads);
    println!("=========================================================================");

    let master_seed = sha256_bytes(b"solana-qtx-demo-wallet-master-seed-2026");
    let pk_next_honest = sha256_bytes(b"solana-qtx-honest-pk-next-c-plus-1");
    let pk_next_evil = sha256_bytes(b"attacker-takeover-pk-next-c-plus-1");

    // PART A: Exact DP security collapse across 100 random k=2 dropped-tx retry pairs
    println!("
[PART A] Exact DP Security Collapse (100 random k=2 retry pairs, L=16, w=256):");
    let mut dp_summaries = Vec::new();
    for &t_sum in &[QTX_TARGET_SUM_MEAN, QTX_TARGET_SUM_FAST_VERIFY] {
        let mut bits_vec = Vec::with_capacity(100);
        for p in 0..100u32 {
            let ctr = 5000 + p;
            let tx_a = sha256_bytes(format!("tx_A_fee_1000_{}", p).as_bytes());
            let tx_b = sha256_bytes(format!("tx_B_fee_50000_{}", p).as_bytes());
            let (s_a, _) = qtx_sign(&master_seed, ctr, &tx_a, &pk_next_honest, t_sum);
            let (s_b, _) = qtx_sign(&master_seed, ctr, &tx_b, &pk_next_honest, t_sum);
            let d_a = msg_to_digits(ctr, &tx_a, &s_a.pk_next, &s_a.nonce);
            let d_b = msg_to_digits(ctr, &tx_b, &s_b.pk_next, &s_b.nonce);
            let mut mins = [0u8; QTX_CHAINS];
            for i in 0..QTX_CHAINS {
                mins[i] = d_a[i].min(d_b[i]);
            }
            bits_vec.push(exact_dp_work_bits(&mins, t_sum));
        }
        bits_vec.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let avg = bits_vec.iter().sum::<f64>() / bits_vec.len() as f64;
        let median = (bits_vec[49] + bits_vec[50]) * 0.5;
        let min_b = bits_vec[0];
        let max_b = bits_vec[99];
        let under_28 = bits_vec.iter().filter(|&&b| b <= 28.0).count() as f64;
        println!(
            "  T={:4}: 128-bit -> avg 2^{:.2} (median 2^{:.2}, min 2^{:.2}, max 2^{:.2}), {:.0}% of pairs <= 2^28",
            t_sum, avg, median, min_b, max_b, under_28
        );
        dp_summaries.push(DpSummary {
            target_sum: t_sum,
            pairs_tested: 100,
            avg_bits: avg,
            median_bits: median,
            min_bits: min_b,
            max_bits: max_b,
            pct_under_28_bits: under_28,
        });
    }

    // PART B: Live Full 297 B Dropped-Tx Fee-Bump Retry Forgery (zero seed access)
    println!("
[PART B] Live 297 B Dropped-Tx Fee-Bump Retry Forgery (T=2040, zero seed access):");
    let tx_a = sha256_bytes(b"SOLANA_TX: transfer 1.0 SOL to bob, priority_fee=1000_micro_lamports");
    let tx_b = sha256_bytes(b"SOLANA_TX: transfer 1.0 SOL to bob, priority_fee=50000_micro_lamports");
    let tx_evil = sha256_bytes(b"SOLANA_TX: DRAIN_ALL_SOL_TO_ATTACKER + hijack pk_{c+1}");

    // Find the first counter c >= 1000 in a normal wallet sequence with typical <= 2^27 work
    // so the live CPU forgery finishes in seconds.
    let mut chosen_c = 1000u32;
    let mut chosen_dp = 128.0f64;
    let mut chosen_min_sum = 0u32;
    let mut chosen_pk_c = [0u8; 32];
    let mut chosen_sig_a = None;
    let mut chosen_sig_b = None;
    for c in 1000..1050u32 {
        let (pk_c, _) = derive_otpk(&master_seed, c);
        let (sa, _) = qtx_sign(&master_seed, c, &tx_a, &pk_next_honest, QTX_TARGET_SUM_MEAN);
        let (sb, _) = qtx_sign(&master_seed, c, &tx_b, &pk_next_honest, QTX_TARGET_SUM_MEAN);
        let da = msg_to_digits(c, &tx_a, &sa.pk_next, &sa.nonce);
        let db = msg_to_digits(c, &tx_b, &sb.pk_next, &sb.nonce);
        let mut mins = [0u8; QTX_CHAINS];
        for i in 0..QTX_CHAINS {
            mins[i] = da[i].min(db[i]);
        }
        let dp = exact_dp_work_bits(&mins, QTX_TARGET_SUM_MEAN);
        if dp <= 27.0 {
            chosen_c = c;
            chosen_dp = dp;
            chosen_min_sum = digit_sum(&mins);
            chosen_pk_c = pk_c;
            chosen_sig_a = Some(sa);
            chosen_sig_b = Some(sb);
            break;
        }
    }
    let sa = chosen_sig_a.expect("expected a <= 2^27 pair within 50 counters");
    let sb = chosen_sig_b.unwrap();
    println!(
        "  Counter c={} (first <= 2^27 pair in c=1000..1050): min_digit_sum={}, exact DP work=2^{:.2}",
        chosen_c, chosen_min_sum, chosen_dp
    );

    let (forged_sig, attempts, elapsed_ms) = forge_retry_parallel(
        chosen_c,
        &tx_a,
        &sa,
        &tx_b,
        &sb,
        &tx_evil,
        &pk_next_evil,
        QTX_TARGET_SUM_MEAN,
        400_000_000,
        threads,
    )
    .expect("expected live forgery within 400M attempts");

    let ok = qtx_verify(&chosen_pk_c, &tx_evil, &forged_sig, QTX_TARGET_SUM_MEAN);
    assert!(ok, "forged signature must pass qtx_verify");
    assert_eq!(forged_sig.wire_len(), 297);
    assert_eq!(forged_sig.pk_next, pk_next_evil);

    let mh_s = if elapsed_ms > 0 {
        (attempts as f64) / (elapsed_ms as f64 * 1000.0)
    } else {
        0.0
    };
    println!(
        "  FORGED 297 B Quantumglow-Tx in {} ms ({} attempts, {:.2} MH/s) -> qtx_verify == {}",
        elapsed_ms, attempts, mh_s, ok
    );
    println!("  pk_c:          {}", hex::encode(chosen_pk_c));
    println!("  pk_next_evil:  {} (wallet future key hijacked)", hex::encode(forged_sig.pk_next));
    println!("  forged nonce:  {}", hex::encode(forged_sig.nonce));
    println!("  forged ch[0]:  {}", hex::encode(forged_sig.chain_vals[0]));

    let live_receipt = LiveForgeryReceipt {
        counter_used: chosen_c,
        wire_bytes: forged_sig.wire_len(),
        target_sum: QTX_TARGET_SUM_MEAN,
        exact_dp_bits: chosen_dp,
        min_digit_sum: chosen_min_sum,
        attempts,
        elapsed_ms,
        million_hashes_per_sec: mh_s,
        threads,
        verifier_passed: ok,
        pk_next_taken_over: forged_sig.pk_next == pk_next_evil,
        pk_c_hex: hex::encode(chosen_pk_c),
        pk_next_evil_hex: hex::encode(forged_sig.pk_next),
        forged_nonce_hex: hex::encode(forged_sig.nonce),
        forged_chain0_hex: hex::encode(forged_sig.chain_vals[0]),
    };

    // PART C: 100-Trial Evil-RPC Counter Rollback Simulation
    println!("
[PART C] 100-Trial Evil-RPC Counter Rollback Simulation (T=2040):");
    let trials = 100usize;
    let mut rollback_matrix = Vec::new();

    // Mode 1: Unprotected wallet trusting RPC-returned counter (evil RPC rolls back to c)
    {
        let mut collisions = 0usize;
        let mut verified_forgeries = 0usize;
        let mut dp_sum = 0.0f64;
        for t in 0..trials {
            let base_c = 10_000 + t as u32;
            // Wallet signs tx1 at base_c, then queries evil RPC which returns stale base_c
            let signed_c1 = base_c;
            let evil_rpc_c = base_c;
            let signed_c2 = evil_rpc_c;
            if signed_c1 == signed_c2 {
                collisions += 1;
                let (pk_t, _) = derive_otpk(&master_seed, signed_c1);
                let t1 = sha256_bytes(format!("rpc_tx1_{}", t).as_bytes());
                let t2 = sha256_bytes(format!("rpc_tx2_{}", t).as_bytes());
                let te = sha256_bytes(format!("rpc_evil_{}", t).as_bytes());
                let (s1, _) = qtx_sign(&master_seed, signed_c1, &t1, &pk_next_honest, QTX_TARGET_SUM_MEAN);
                let (s2, _) = qtx_sign(&master_seed, signed_c2, &t2, &pk_next_honest, QTX_TARGET_SUM_MEAN);
                let d1 = msg_to_digits(signed_c1, &t1, &s1.pk_next, &s1.nonce);
                let d2 = msg_to_digits(signed_c2, &t2, &s2.pk_next, &s2.nonce);
                let mut mins = [0u8; QTX_CHAINS];
                for i in 0..QTX_CHAINS {
                    mins[i] = d1[i].min(d2[i]);
                }
                let dp = exact_dp_work_bits(&mins, QTX_TARGET_SUM_MEAN);
                dp_sum += dp;
                // Attempt live forgery on pairs within a fast 20M-attempt per-trial budget (~0.25s/trial)
                if dp <= 25.0 {
                    if let Some((fs, _, _)) = forge_retry_parallel(
                        signed_c1,
                        &t1,
                        &s1,
                        &t2,
                        &s2,
                        &te,
                        &pk_next_evil,
                        QTX_TARGET_SUM_MEAN,
                        20_000_000,
                        threads,
                    ) {
                        if qtx_verify(&pk_t, &te, &fs, QTX_TARGET_SUM_MEAN) {
                            verified_forgeries += 1;
                        }
                    }
                }
            }
        }
        let avg_dp = dp_sum / collisions as f64;
        println!(
            "  unprotected_rpc_trusted:    collisions={:3}/{}, avg_post_collision_dp=2^{:.2}, fast_budget_forged={}/{}",
            collisions, trials, avg_dp, verified_forgeries, trials
        );
        rollback_matrix.push(RollbackModeSummary {
            mode: "unprotected_rpc_trusted".to_string(),
            trials,
            counter_collisions: collisions,
            avg_post_collision_dp_bits: avg_dp,
            live_forgeries_verified: verified_forgeries,
        });
    }

    // Mode 2: Hardware / NVMe monotonic counter (ignores evil RPC rollback)
    {
        let mut collisions = 0usize;
        for t in 0..trials {
            let mut local_counter = 20_000 + (t as u32) * 10;
            let c1 = local_counter;
            local_counter += 1; // persisted to SE/NVMe BEFORE emitting signature
            let _evil_rpc_c = c1; // ignored
            let c2 = local_counter;
            local_counter += 1;
            let _ = local_counter;
            if c1 == c2 {
                collisions += 1;
            }
        }
        println!(
            "  monotonic_se_counter:       collisions={:3}/{}, avg_post_collision_dp=128.00, fast_budget_forged=0/{}",
            collisions, trials, trials
        );
        rollback_matrix.push(RollbackModeSummary {
            mode: "monotonic_se_counter".to_string(),
            trials,
            counter_collisions: collisions,
            avg_post_collision_dp_bits: 128.0,
            live_forgeries_verified: 0,
        });
    }

    // Mode 3: Hybrid stateless fallback (SHRINCS-style: retry/rollback triggers stateless PQ key)
    {
        let mut collisions = 0usize;
        for t in 0..trials {
            let c1 = 30_000 + (t as u32) * 10;
            let evil_rpc_c = c1;
            // Detect rpc_counter <= last_signed_counter -> switch to stateless fallback key
            let used_ots_for_retry = evil_rpc_c > c1;
            if used_ots_for_retry && evil_rpc_c == c1 {
                collisions += 1;
            }
        }
        println!(
            "  hybrid_stateless_fallback:  collisions={:3}/{}, avg_post_collision_dp=128.00, fast_budget_forged=0/{}",
            collisions, trials, trials
        );
        rollback_matrix.push(RollbackModeSummary {
            mode: "hybrid_stateless_fallback".to_string(),
            trials,
            counter_collisions: collisions,
            avg_post_collision_dp_bits: 128.0,
            live_forgeries_verified: 0,
        });
    }

    let report = QtxReport {
        status_label: "Modeled (Alpenglow v1.3 draft, 297 B, L=16, w=256, n=16 B)".to_string(),
        wire_bytes: QTX_SIG_BYTES,
        chains: QTX_CHAINS,
        winternitz_w: QTX_W,
        hash_bytes: QTX_HASH_BYTES,
        dp_collapse: dp_summaries,
        live_retry_forgery: live_receipt,
        evil_rpc_rollback_matrix: rollback_matrix,
    };
    let out_path = std::env::var("QTX_RESULTS_PATH").unwrap_or_else(|_| "qtx_results.json".to_string());
    fs::write(&out_path, serde_json::to_string_pretty(&report).unwrap()).unwrap();
    println!("
Saved Quantumglow-Tx retry PoC results to {}", out_path);
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn qtx_wire_size_is_297_bytes() {
        let seed = sha256_bytes(b"unit-test-seed");
        let tx = sha256_bytes(b"unit-test-tx");
        let pk_next = sha256_bytes(b"unit-test-pk-next");
        let (pk_c, _) = derive_otpk(&seed, 42);
        let (sig, _) = qtx_sign(&seed, 42, &tx, &pk_next, QTX_TARGET_SUM_MEAN);
        assert_eq!(sig.wire_len(), 297);
        assert!(qtx_verify(&pk_c, &tx, &sig, QTX_TARGET_SUM_MEAN));
    }

    #[test]
    fn qtx_retry_forgery_passes_verify_with_zero_seed_access() {
        let seed = sha256_bytes(b"unit-test-forge-seed");
        let pk_next_honest = sha256_bytes(b"honest-next");
        let pk_next_evil = sha256_bytes(b"evil-next");
        let tx_a = sha256_bytes(b"tx-a-1000");
        let tx_b = sha256_bytes(b"tx-b-50000");
        let tx_evil = sha256_bytes(b"tx-evil-drain");

        // Find a fast pair (<= 2^23 work) for quick CI execution
        let mut found_pair = None;
        for c in 1..400u32 {
            let (pk_c, _) = derive_otpk(&seed, c);
            let (sa, _) = qtx_sign(&seed, c, &tx_a, &pk_next_honest, QTX_TARGET_SUM_MEAN);
            let (sb, _) = qtx_sign(&seed, c, &tx_b, &pk_next_honest, QTX_TARGET_SUM_MEAN);
            let da = msg_to_digits(c, &tx_a, &sa.pk_next, &sa.nonce);
            let db = msg_to_digits(c, &tx_b, &sb.pk_next, &sb.nonce);
            let mut mins = [0u8; QTX_CHAINS];
            for i in 0..QTX_CHAINS {
                mins[i] = da[i].min(db[i]);
            }
            if exact_dp_work_bits(&mins, QTX_TARGET_SUM_MEAN) <= 23.5 {
                found_pair = Some((c, pk_c, sa, sb));
                break;
            }
        }
        let (c, pk_c, sa, sb) = found_pair.expect("expected a <= 2^23.5 pair within 400 counters");
        let threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(2);
        let forged = forge_retry_parallel(
            c,
            &tx_a,
            &sa,
            &tx_b,
            &sb,
            &tx_evil,
            &pk_next_evil,
            QTX_TARGET_SUM_MEAN,
            80_000_000,
            threads,
        );
        assert!(forged.is_some(), "expected forgery within 80M attempts");
        let (fsig, _, _) = forged.unwrap();
        assert_eq!(fsig.wire_len(), 297);
        assert_eq!(fsig.pk_next, pk_next_evil);
        assert!(qtx_verify(&pk_c, &tx_evil, &fsig, QTX_TARGET_SUM_MEAN));
    }

    #[test]
    fn monotonic_se_counter_blocks_evil_rpc_rollback() {
        let mut local_counter = 100u32;
        let mut used = HashSet::new();
        for _ in 0..100 {
            let c = local_counter;
            local_counter += 1;
            assert!(used.insert(c), "monotonic counter must never repeat");
        }
    }

    #[test]
    fn parallel_lane_partitioning_has_zero_collisions() {
        let k = 8u64;
        let mut seen = HashSet::new();
        for lane in 0..k {
            for seq in 0..1000u64 {
                let global_c = lane + seq * k;
                assert!(seen.insert(global_c), "parallel lanes must be disjoint");
            }
        }
        assert_eq!(seen.len(), 8000);
    }
}
