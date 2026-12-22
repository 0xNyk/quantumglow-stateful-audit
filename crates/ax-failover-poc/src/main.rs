use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fs;
use std::time::Instant;

/// Ax (Alpenglow XMSS) parameters from Anza Alpenglow Whitepaper v1.2, Section 5.2 (July 29, 2026):
/// - Security level: 192 bits (24-byte hash outputs, NIST Category 3)
/// - Winternitz width: w = 32 (5 bits/digit, chain steps 0..=31)
/// - Message chains: L = 39 (39 * 5 = 195 bits >= 192 bits)
/// - Signature size: 39 * 24 B + 16 B nonce = 952 bytes (exact match to v1.2 Section 5.2 p. 51)
/// - Target sum options: T = 604 (fast sign, floor(39 * 31 / 2)) or T = 781 (raised fast-verify)
/// - Per-slot key schedule: r = 9 full W-OTS+ keys/slot + 4 zero-bit commitments/slot = 13 keys/slot
/// - Slot time: 200 ms (SIMD-0525)
const HASH_LEN: usize = 24;
const W: usize = 32;
const MAX_STEP: u8 = (W - 1) as u8; // 31
const L_FULL: usize = 39;
const AX_SIG_BYTES: usize = L_FULL * HASH_LEN + 16; // 952 bytes
const AX_KEYS_PER_SLOT: u64 = 9;
const TARGET_SUM_BASE: u32 = 604;
const TARGET_SUM_RAISED: u32 = 781;

type Hash24 = [u8; HASH_LEN];

/// Domain-separated W-OTS+ chain step: F(slot, role, chain_idx, step, x)
fn chain_step(slot: u64, role: u8, chain_idx: u8, step: u8, x: &Hash24) -> Hash24 {
    let mut hasher = Sha256::new();
    hasher.update(b"AX-WOTS-CHAIN-V1");
    hasher.update(slot.to_le_bytes());
    hasher.update([role, chain_idx, step]);
    hasher.update(x);
    let digest = hasher.finalize();
    let mut out = [0u8; HASH_LEN];
    out.copy_from_slice(&digest[..HASH_LEN]);
    out
}

fn chain_advance(slot: u64, role: u8, chain_idx: u8, start_step: u8, steps: u8, start_val: &Hash24) -> Hash24 {
    let mut cur = *start_val;
    for s in 0..steps {
        cur = chain_step(slot, role, chain_idx, start_step + s, &cur);
    }
    cur
}

fn derive_sk(master_seed: &[u8; 32], slot: u64, role: u8, chain_idx: u8) -> Hash24 {
    let mut hasher = Sha256::new();
    hasher.update(b"AX-WOTS-SK-V1");
    hasher.update(master_seed);
    hasher.update(slot.to_le_bytes());
    hasher.update([role, chain_idx]);
    let digest = hasher.finalize();
    let mut out = [0u8; HASH_LEN];
    out.copy_from_slice(&digest[..HASH_LEN]);
    out
}

fn derive_otpk(master_seed: &[u8; 32], slot: u64, role: u8, num_chains: usize) -> (Hash24, Vec<Hash24>) {
    let mut endpoints = Vec::with_capacity(num_chains);
    let mut hasher = Sha256::new();
    hasher.update(b"AX-WOTS-PK-V1");
    hasher.update(slot.to_le_bytes());
    hasher.update([role]);
    for i in 0..num_chains {
        let sk_i = derive_sk(master_seed, slot, role, i as u8);
        let pk_i = chain_advance(slot, role, i as u8, 0, MAX_STEP, &sk_i);
        hasher.update(pk_i);
        endpoints.push(pk_i);
    }
    let digest = hasher.finalize();
    let mut root = [0u8; HASH_LEN];
    root.copy_from_slice(&digest[..HASH_LEN]);
    (root, endpoints)
}

/// Hash (slot, role, block_hash, nonce) into num_chains base-32 digits (each 0..=31)
fn msg_to_digits(slot: u64, role: u8, block_hash: &[u8; 32], nonce: &[u8; 16], num_chains: usize) -> Vec<u8> {
    let mut hasher = Sha256::new();
    hasher.update(b"AX-WOTS-MSG-V1");
    hasher.update(slot.to_le_bytes());
    hasher.update([role]);
    hasher.update(block_hash);
    hasher.update(nonce);
    let d = hasher.finalize();
    let mut digits = Vec::with_capacity(num_chains);
    for i in 0..num_chains {
        let bit_pos = i * 5;
        let byte_idx = bit_pos / 8;
        let bit_off = bit_pos % 8;
        let raw = u16::from_le_bytes([d[byte_idx], d[byte_idx + 1]]);
        digits.push(((raw >> bit_off) & 0x1F) as u8);
    }
    digits
}

fn digit_sum(digits: &[u8]) -> u32 {
    digits.iter().map(|&x| x as u32).sum()
}

#[derive(Clone)]
struct AxSignature {
    slot: u64,
    role: u8,
    nonce: [u8; 16],
    chain_vals: Vec<Hash24>,
}

impl AxSignature {
    fn wire_len(&self) -> usize {
        self.chain_vals.len() * HASH_LEN + self.nonce.len()
    }
}

fn ax_sign(
    master_seed: &[u8; 32],
    slot: u64,
    role: u8,
    block_hash: &[u8; 32],
    num_chains: usize,
    target_sum: u32,
) -> (AxSignature, u64) {
    let mut ctr: u64 = 0;
    loop {
        let mut nonce = [0u8; 16];
        nonce[0..8].copy_from_slice(&ctr.to_le_bytes());
        let digits = msg_to_digits(slot, role, block_hash, &nonce, num_chains);
        if digit_sum(&digits) == target_sum {
            let mut chain_vals = Vec::with_capacity(num_chains);
            for (i, &d_i) in digits.iter().enumerate() {
                let sk_i = derive_sk(master_seed, slot, role, i as u8);
                let val_i = chain_advance(slot, role, i as u8, 0, d_i, &sk_i);
                chain_vals.push(val_i);
            }
            return (AxSignature { slot, role, nonce, chain_vals }, ctr + 1);
        }
        ctr += 1;
    }
}

fn ax_verify(
    expected_pk_root: &Hash24,
    slot: u64,
    role: u8,
    block_hash: &[u8; 32],
    sig: &AxSignature,
    num_chains: usize,
    target_sum: u32,
) -> bool {
    if sig.slot != slot || sig.role != role || sig.chain_vals.len() != num_chains {
        return false;
    }
    let digits = msg_to_digits(slot, role, block_hash, &sig.nonce, num_chains);
    if digit_sum(&digits) != target_sum {
        return false;
    }
    let mut hasher = Sha256::new();
    hasher.update(b"AX-WOTS-PK-V1");
    hasher.update(slot.to_le_bytes());
    hasher.update([role]);
    for (i, &d_i) in digits.iter().enumerate() {
        let rem = MAX_STEP - d_i;
        let ep = chain_advance(slot, role, i as u8, d_i, rem, &sig.chain_vals[i]);
        hasher.update(ep);
    }
    let digest = hasher.finalize();
    let mut root = [0u8; HASH_LEN];
    root.copy_from_slice(&digest[..HASH_LEN]);
    &root == expected_pk_root
}

/// Automated Chain-Extraction Forgery Engine (ZERO access to master_seed).
/// Takes ONLY (block1, sig1) and (block2, sig2) from the SAME (slot, role) leaf,
/// extracts min_step[i] = min(d1[i], d2[i]), and grinds a 16-byte nonce on target_block.
fn forge_third_vote(
    slot: u64,
    role: u8,
    block1: &[u8; 32],
    sig1: &AxSignature,
    block2: &[u8; 32],
    sig2: &AxSignature,
    target_block: &[u8; 32],
    num_chains: usize,
    target_sum: u32,
    max_attempts: u64,
) -> Option<(AxSignature, u64, u32)> {
    let d1 = msg_to_digits(slot, role, block1, &sig1.nonce, num_chains);
    let d2 = msg_to_digits(slot, role, block2, &sig2.nonce, num_chains);

    let mut min_steps = vec![0u8; num_chains];
    let mut leaked_vals = vec![[0u8; HASH_LEN]; num_chains];
    let mut min_sum: u32 = 0;
    for i in 0..num_chains {
        if d1[i] <= d2[i] {
            min_steps[i] = d1[i];
            leaked_vals[i] = sig1.chain_vals[i];
        } else {
            min_steps[i] = d2[i];
            leaked_vals[i] = sig2.chain_vals[i];
        }
        min_sum += min_steps[i] as u32;
    }

    for ctr in 0..max_attempts {
        let mut nonce = [0u8; 16];
        nonce[0..8].copy_from_slice(&ctr.to_le_bytes());
        nonce[8..16].copy_from_slice(b"FORGE_AX");
        let d3 = msg_to_digits(slot, role, target_block, &nonce, num_chains);
        if digit_sum(&d3) != target_sum {
            continue;
        }
        let mut dominated = true;
        for i in 0..num_chains {
            if d3[i] < min_steps[i] {
                dominated = false;
                break;
            }
        }
        if dominated {
            let mut forged_vals = Vec::with_capacity(num_chains);
            for i in 0..num_chains {
                let delta = d3[i] - min_steps[i];
                let v = chain_advance(slot, role, i as u8, min_steps[i], delta, &leaked_vals[i]);
                forged_vals.push(v);
            }
            return Some((
                AxSignature {
                    slot,
                    role,
                    nonce,
                    chain_vals: forged_vals,
                },
                ctr + 1,
                min_sum,
            ));
        }
    }
    None
}


/// Exact dynamic programming calculation of:
///   Pr[ sum(d_i) == target_sum AND forall i, d_i >= min_steps[i] ]
/// where each d_i is i.i.d. Uniform({0..=31}) across num_chains chains.
/// Returns log2(expected_attempts) = -log2(probability).
fn exact_forge_work_bits(min_steps: &[u8], target_sum: u32) -> f64 {
    let t = target_sum as usize;
    let mut dp = vec![0.0f64; t + 1];
    dp[0] = 1.0;
    for &m in min_steps {
        let mut next = vec![0.0f64; t + 1];
        let m_us = m as usize;
        for s in 0..=t {
            let ways = dp[s];
            if ways == 0.0 {
                continue;
            }
            for d in m_us..W {
                if s + d <= t {
                    next[s + d] += ways;
                }
            }
        }
        dp = next;
    }
    let valid_tuples = dp[t];
    if valid_tuples <= 0.0 {
        return f64::INFINITY;
    }
    let total_bits = (min_steps.len() as f64) * 5.0; // log2(32^L)
    total_bits - valid_tuples.log2()
}

struct ValidatorNode {
    master_seed: [u8; 32],
    persisted_slot: u64,
    last_signed_slot_in_ram: u64,
}

#[derive(Serialize)]
struct FailoverTrialSummary {
    mode: String,
    trials: usize,
    delta_slots: u64,
    jump_k_slots: u64,
    leaf_collisions: usize,
    forgeries_verified: usize,
}

#[derive(Serialize)]
struct TargetSumStats {
    num_chains: usize,
    target_sum: u32,
    pairs_tested: usize,
    avg_min_sum: f64,
    avg_slack_above_min: f64,
    random_3rd_vote_domination_rate_when_sum_matches: f64,
    chosen_block_forgeries_succeeded: usize,
    avg_attempts_to_forge: f64,
}

#[derive(Serialize)]
struct BenchmarkReport {
    ax_params: String,
    full_39chain_wire_bytes: usize,
    full_39chain_forged: bool,
    full_39chain_target_sum: u32,
    full_39chain_attempts: u64,
    full_39chain_elapsed_ms: u128,
    full_39chain_min_digit_sum: u32,
    full_39chain_verifier_passed: bool,
    t604_vs_t781_dominance: Vec<TargetSumStats>,
    failover_chaos: Vec<FailoverTrialSummary>,
}

fn main() {
    let master_seed = [0x42u8; 32];
    let slot: u64 = 1_966_700;
    let role: u8 = 0;

    println!("=== EXPERIMENT 4: QUANTUMGLOW AX STATEFUL FAILOVER EXPLOIT + SAFE-JUMP DEFENSE ===");
    println!("Parameters (Alpenglow v1.2 Sec 5.2): w={}, 192-bit ({}B hashes), L={} chains, sig={}B, r={} W-OTS+ keys/slot (200 ms/slot)",
        W, HASH_LEN, L_FULL, AX_SIG_BYTES, AX_KEYS_PER_SLOT);

    // PART A: 2-Node Active/Passive 200 ms Failover Simulation (Unprotected)
    let mut primary = ValidatorNode {
        master_seed,
        persisted_slot: slot - 1,
        last_signed_slot_in_ram: slot - 1,
    };
    let mut standby = ValidatorNode {
        master_seed,
        persisted_slot: primary.persisted_slot,
        last_signed_slot_in_ram: primary.persisted_slot,
    };

    let (pk_root, _) = derive_otpk(&master_seed, slot, role, L_FULL);
    let block_a = [0xAAu8; 32];
    let block_b = [0xBBu8; 32];
    let block_evil = [0xEEu8; 32];

    // Primary signs Vote_1 for slot on block_a, then crashes BEFORE fsync/replication
    primary.last_signed_slot_in_ram = slot;
    let (sig_a, sign_a_steps) = ax_sign(&primary.master_seed, slot, role, &block_a, L_FULL, TARGET_SUM_RAISED);
    assert!(ax_verify(&pk_root, slot, role, &block_a, &sig_a, L_FULL, TARGET_SUM_RAISED));
    assert_eq!(sig_a.wire_len(), AX_SIG_BYTES);

    // Standby wakes up with stale persisted_slot = slot - 1, signs Vote_2 for SAME slot on block_b
    let standby_next_slot = standby.persisted_slot + 1;
    assert_eq!(standby_next_slot, slot);
    standby.last_signed_slot_in_ram = standby_next_slot;
    let (sig_b, sign_b_steps) = ax_sign(&standby.master_seed, standby_next_slot, role, &block_b, L_FULL, TARGET_SUM_RAISED);
    assert!(ax_verify(&pk_root, slot, role, &block_b, &sig_b, L_FULL, TARGET_SUM_RAISED));

    println!("
[PART A] Unprotected 1-slot (200 ms) Failover Leaf Collision:");
    println!("  Primary signed slot {} block_A (sig={}B, grinding_steps={}) -> CRASH before fsync", slot, sig_a.wire_len(), sign_a_steps);
    println!("  Standby woke with stale persisted_slot={} -> signed SAME slot {} block_B (grinding_steps={})", standby.persisted_slot, standby_next_slot, sign_b_steps);

    // PART B: LIVE FULL-STRENGTH 39-CHAIN (192-bit, 952-byte) AX FORGERY
    println!("
[PART B] Running LIVE full-strength 39-chain (192-bit, 952B, T={}) forgery on attacker-chosen block_EVIL...", TARGET_SUM_RAISED);
    let t0 = Instant::now();
    let mut full_forged = false;
    let mut full_attempts = 0u64;
    let mut full_min_sum = 0u32;
    let mut full_verified = false;
    let mut used_t = TARGET_SUM_RAISED;

    if let Some((forged_sig, attempts, min_sum)) = forge_third_vote(
        slot, role, &block_a, &sig_a, &block_b, &sig_b, &block_evil,
        L_FULL, TARGET_SUM_RAISED, 25_000_000,
    ) {
        let ok = ax_verify(&pk_root, slot, role, &block_evil, &forged_sig, L_FULL, TARGET_SUM_RAISED);
        full_forged = true;
        full_attempts = attempts;
        full_min_sum = min_sum;
        full_verified = ok;
        println!("  [FORGERY SUCCEEDED] Full 39-chain 952B Ax signature forged on block_EVIL!");
        println!("  Attempts: {}, Elapsed: {} ms, min_digit_sum: {}, ax_verify = {}",
            attempts, t0.elapsed().as_millis(), min_sum, ok);
        println!("  Forged nonce hex: {}", hex::encode(forged_sig.nonce));
        println!("  Forged chain[0] hex: {}", hex::encode(forged_sig.chain_vals[0]));
        assert!(ok, "Forged signature MUST pass real Ax verifier");
    } else {
        println!("  Did not hit within 25M on T=781; trying T=604 base target...");
        used_t = TARGET_SUM_BASE;
        let (sa2, _) = ax_sign(&master_seed, slot, role, &block_a, L_FULL, TARGET_SUM_BASE);
        let (sb2, _) = ax_sign(&master_seed, slot, role, &block_b, L_FULL, TARGET_SUM_BASE);
        if let Some((forged_sig, attempts, min_sum)) = forge_third_vote(
            slot, role, &block_a, &sa2, &block_b, &sb2, &block_evil,
            L_FULL, TARGET_SUM_BASE, 25_000_000,
        ) {
            let ok = ax_verify(&pk_root, slot, role, &block_evil, &forged_sig, L_FULL, TARGET_SUM_BASE);
            full_forged = true;
            full_attempts = attempts;
            full_min_sum = min_sum;
            full_verified = ok;
            println!("  [FORGERY SUCCEEDED on T=604] Attempts: {}, Elapsed: {} ms, min_digit_sum: {}, ax_verify = {}",
                attempts, t0.elapsed().as_millis(), min_sum, ok);
            assert!(ok);
        }
    }
    let full_elapsed_ms = t0.elapsed().as_millis();


    // PART B2: Exact DP Security-Collapse Measurement on Full 39-Chain (192-bit, 952B) Ax
    println!("\n[PART B2] Exact DP Forgery Work-Factor (Full 39-chain, 192-bit, 952B Ax):");
    for &(t_sum, label) in &[(TARGET_SUM_BASE, "T=604 (fast-sign)"), (TARGET_SUM_RAISED, "T=781 (Anza recommended fast-verify)")] {
        for &k_leaked in &[2usize, 3usize, 4usize] {
            let trials_dp = 20usize;
            let mut bits_sum = 0.0f64;
            let mut min_bits = f64::INFINITY;
            let mut max_bits = 0.0f64;
            for tr in 0..trials_dp {
                let s_dp = slot + 5000 + (tr as u64);
                let mut mins = vec![MAX_STEP; L_FULL];
                for j in 0..k_leaked {
                    let mut blk = [0u8; 32];
                    blk[0] = tr as u8;
                    blk[1] = j as u8;
                    blk[31] = (t_sum & 0xFF) as u8;
                    let (sig_j, _) = ax_sign(&master_seed, s_dp, role, &blk, L_FULL, t_sum);
                    let dj = msg_to_digits(s_dp, role, &blk, &sig_j.nonce, L_FULL);
                    for i in 0..L_FULL {
                        if dj[i] < mins[i] {
                            mins[i] = dj[i];
                        }
                    }
                }
                let wb = exact_forge_work_bits(&mins, t_sum);
                bits_sum += wb;
                if wb < min_bits { min_bits = wb; }
                if wb > max_bits { max_bits = wb; }
            }
            let avg_bits = bits_sum / trials_dp as f64;
            println!("  {:38} | k={} reused sigs -> avg 2^{:.2} work (min 2^{:.2}, max 2^{:.2}) [collapse from 192b: -{:.1} bits]",
                label, k_leaked, avg_bits, min_bits, max_bits, 192.0 - avg_bits);
        }
    }


    // PART B3: Live Full 39-Chain (192-bit, 952B, T=604) Forgery under 4-way stale-state boot-loop
    println!("\n[PART B3] Live Full 39-Chain (192-bit, 952B, T=604) Forgery (4-way stale-state boot-loop):");
    let boot_slot = slot + 9000;
    let (pk_boot, _) = derive_otpk(&master_seed, boot_slot, role, L_FULL);
    let mut boot_mins = vec![MAX_STEP; L_FULL];
    let mut boot_leaked = vec![[0u8; HASH_LEN]; L_FULL];
    for j in 0..4u8 {
        let mut blk = [0u8; 32];
        blk[0] = 0xD0 + j;
        blk[31] = 0x04;
        let (sig_j, _) = ax_sign(&master_seed, boot_slot, role, &blk, L_FULL, TARGET_SUM_BASE);
        assert!(ax_verify(&pk_boot, boot_slot, role, &blk, &sig_j, L_FULL, TARGET_SUM_BASE));
        let dj = msg_to_digits(boot_slot, role, &blk, &sig_j.nonce, L_FULL);
        for i in 0..L_FULL {
            if dj[i] < boot_mins[i] {
                boot_mins[i] = dj[i];
                boot_leaked[i] = sig_j.chain_vals[i];
            }
        }
    }
    let boot_wb = exact_forge_work_bits(&boot_mins, TARGET_SUM_BASE);
    let t_boot = Instant::now();
    let mut boot_forged_ok = false;
    for ctr in 0..30_000_000u64 {
        let mut nonce = [0u8; 16];
        nonce[0..8].copy_from_slice(&ctr.to_le_bytes());
        nonce[8..16].copy_from_slice(b"BOOTLOOP");
        let d3 = msg_to_digits(boot_slot, role, &block_evil, &nonce, L_FULL);
        if digit_sum(&d3) != TARGET_SUM_BASE { continue; }
        if (0..L_FULL).all(|i| d3[i] >= boot_mins[i]) {
            let forged_vals: Vec<Hash24> = (0..L_FULL)
                .map(|i| chain_advance(boot_slot, role, i as u8, boot_mins[i], d3[i] - boot_mins[i], &boot_leaked[i]))
                .collect();
            let fsig = AxSignature { slot: boot_slot, role, nonce, chain_vals: forged_vals };
            let ok = ax_verify(&pk_boot, boot_slot, role, &block_evil, &fsig, L_FULL, TARGET_SUM_BASE);
            assert!(ok);
            assert_eq!(fsig.wire_len(), AX_SIG_BYTES);
            println!("  [LIVE 952B FORGERY VERIFIED] slot={}, expected_work=2^{:.2}, actual_attempts={}, elapsed={} ms, sig={}B, ax_verify={}",
                boot_slot, boot_wb, ctr + 1, t_boot.elapsed().as_millis(), fsig.wire_len(), ok);
            println!("  Forged nonce hex:    {}", hex::encode(fsig.nonce));
            println!("  Forged chain[0] hex: {}", hex::encode(fsig.chain_vals[0]));
            println!("  Public key root hex: {}", hex::encode(pk_boot));
            boot_forged_ok = true;
            break;
        }
    }
    if !boot_forged_ok {
        println!("  Boot-loop expected work was 2^{:.2}; did not hit within 30M", boot_wb);
    }

    // PART C: Statistical Forgery Benchmark across random vote pairs
    println!("
[PART C] Benchmarking forgery rates across random vote pairs...");
    let mut stats_vec = Vec::new();
    for &(l_ch, t_sum, pairs, max_att) in &[
        (12usize, 186u32, 50usize, 500_000u64),
        (12usize, 240u32, 50usize, 500_000u64),
        (20usize, 310u32, 20usize, 2_000_000u64),
        (20usize, 400u32, 20usize, 2_000_000u64),
    ] {
        let mut sum_min = 0.0f64;
        let mut sum_slack = 0.0f64;
        let mut succeeded = 0usize;
        let mut total_att = 0u64;
        let mut sum_match_total = 0u64;
        let mut sum_match_dom = 0u64;

        for p in 0..pairs {
            let s_p = slot + 100 + p as u64;
            let (pk_p, _) = derive_otpk(&master_seed, s_p, role, l_ch);
            let mut b1 = [0u8; 32]; b1[0] = p as u8; b1[1] = 1;
            let mut b2 = [0u8; 32]; b2[0] = p as u8; b2[1] = 2;
            let mut b3 = [0u8; 32]; b3[0] = p as u8; b3[1] = 3;
            let (s1, _) = ax_sign(&master_seed, s_p, role, &b1, l_ch, t_sum);
            let (s2, _) = ax_sign(&master_seed, s_p, role, &b2, l_ch, t_sum);

            let d1 = msg_to_digits(s_p, role, &b1, &s1.nonce, l_ch);
            let d2 = msg_to_digits(s_p, role, &b2, &s2.nonce, l_ch);
            let mins: Vec<u8> = (0..l_ch).map(|i| d1[i].min(d2[i])).collect();
            let ms: u32 = mins.iter().map(|&x| x as u32).sum();
            sum_min += ms as f64;
            sum_slack += (t_sum as f64) - (ms as f64);

            for k in 0..10_000u64 {
                let mut n = [0u8; 16];
                n[0..8].copy_from_slice(&k.to_le_bytes());
                let d3 = msg_to_digits(s_p, role, &b3, &n, l_ch);
                if digit_sum(&d3) == t_sum {
                    sum_match_total += 1;
                    if (0..l_ch).all(|i| d3[i] >= mins[i]) {
                        sum_match_dom += 1;
                    }
                }
            }

            if let Some((fsig, att, _)) = forge_third_vote(s_p, role, &b1, &s1, &b2, &s2, &b3, l_ch, t_sum, max_att) {
                assert!(ax_verify(&pk_p, s_p, role, &b3, &fsig, l_ch, t_sum));
                succeeded += 1;
                total_att += att;
            }
        }
        let dom_rate = if sum_match_total > 0 { sum_match_dom as f64 / sum_match_total as f64 } else { 0.0 };
        let avg_att = if succeeded > 0 { total_att as f64 / succeeded as f64 } else { 0.0 };
        println!("  L={:2}, T={:3}: pairs={:2}, forged={:2}/{:2}, avg_min_sum={:5.1}, avg_slack={:5.1}, dom_rate|sum=T: {:.6}, avg_forge_attempts={:.0}",
            l_ch, t_sum, pairs, succeeded, pairs, sum_min / pairs as f64, sum_slack / pairs as f64, dom_rate, avg_att);
        stats_vec.push(TargetSumStats {
            num_chains: l_ch,
            target_sum: t_sum,
            pairs_tested: pairs,
            avg_min_sum: sum_min / pairs as f64,
            avg_slack_above_min: sum_slack / pairs as f64,
            random_3rd_vote_domination_rate_when_sum_matches: dom_rate,
            chosen_block_forgeries_succeeded: succeeded,
            avg_attempts_to_forge: avg_att,
        });
    }

    // PART D: Failover Chaos Matrix (Unprotected vs Safe-Jump K >= delta + 1)
    println!("
[PART D] 2-Node Failover Chaos Matrix (100 trials each, 200 ms slots, r=9 keys/slot):");
    let mut chaos_results = Vec::new();
    for &(mode, delta_slots, jump_k_slots) in &[
        ("unprotected_no_jump", 1u64, 0u64),
        ("insufficient_jump_k_eq_delta", 3u64, 3u64),
        ("safe_jump_k_eq_delta_plus_1_lag1", 1u64, 2u64),
        ("safe_jump_k_eq_delta_plus_1_lag5", 5u64, 6u64),
        ("safe_jump_k_eq_delta_plus_1_lag25_5sec", 25u64, 26u64),
    ] {
        let trials = 100usize;
        let mut collisions = 0usize;
        let mut forgeries = 0usize;
        for t in 0..trials {
            let base_slot = 2_000_000 + (t as u64) * 100;
            // Primary persists base_slot, then signs delta_slots more slots in RAM before crashing
            let primary_max_slot = base_slot + delta_slots;
            let primary_max_leaf = primary_max_slot * AX_KEYS_PER_SLOT + (AX_KEYS_PER_SLOT - 1);

            // Standby wakes up with persisted base_slot and applies failover jump jump_k_slots
            let standby_start_slot = if jump_k_slots == 0 {
                base_slot + 1
            } else {
                base_slot + jump_k_slots
            };
            let standby_min_leaf = standby_start_slot * AX_KEYS_PER_SLOT;

            if standby_min_leaf <= primary_max_leaf {
                collisions += 1;
                let col_slot = standby_start_slot;
                let (pk_c, _) = derive_otpk(&master_seed, col_slot, 0, 12);
                let mut ba = [0u8; 32]; ba[0] = t as u8; ba[31] = 0xA1;
                let mut bb = [0u8; 32]; bb[0] = t as u8; bb[31] = 0xB2;
                let mut bc = [0u8; 32]; bc[0] = t as u8; bc[31] = 0xC3;
                let (sa, _) = ax_sign(&master_seed, col_slot, 0, &ba, 12, 186);
                let (sb, _) = ax_sign(&master_seed, col_slot, 0, &bb, 12, 186);
                if let Some((fc, _, _)) = forge_third_vote(col_slot, 0, &ba, &sa, &bb, &sb, &bc, 12, 186, 500_000) {
                    if ax_verify(&pk_c, col_slot, 0, &bc, &fc, 12, 186) {
                        forgeries += 1;
                    }
                }
            }
        }
        println!("  {:40} delta={:2} slots ({:4} ms), K_slots={:2} -> collisions={:3}/{}, verified_forgeries={:3}/{}",
            mode, delta_slots, delta_slots * 200, jump_k_slots, collisions, trials, forgeries, trials);
        chaos_results.push(FailoverTrialSummary {
            mode: mode.to_string(),
            trials,
            delta_slots,
            jump_k_slots,
            leaf_collisions: collisions,
            forgeries_verified: forgeries,
        });
    }

    let report = BenchmarkReport {
        ax_params: "Alpenglow v1.2 Sec 5.2: w=32, 192-bit (24B), L=39 chains, 952B sig, r=9 keys/slot, 200ms/slot".to_string(),
        full_39chain_wire_bytes: AX_SIG_BYTES,
        full_39chain_forged: full_forged,
        full_39chain_target_sum: used_t,
        full_39chain_attempts: full_attempts,
        full_39chain_elapsed_ms: full_elapsed_ms,
        full_39chain_min_digit_sum: full_min_sum,
        full_39chain_verifier_passed: full_verified,
        t604_vs_t781_dominance: stats_vec,
        failover_chaos: chaos_results,
    };
    fs::write(
        "ax_results.json",
        serde_json::to_string_pretty(&report).unwrap(),
    ).unwrap();
    println!("
Saved full Ax failover results to ax_results.json");
}


#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ax_wire_size_is_952_bytes() {
        let seed = [0x42u8; 32];
        let block = [0x11u8; 32];
        let (pk, _) = derive_otpk(&seed, 1_975_600, 0, L_FULL);
        let (sig, _) = ax_sign(&seed, 1_975_600, 0, &block, L_FULL, TARGET_SUM_BASE);
        assert_eq!(sig.wire_len(), 952);
        assert!(ax_verify(&pk, 1_975_600, 0, &block, &sig, L_FULL, TARGET_SUM_BASE));
    }

    #[test]
    fn ax_forged_vote_passes_verify_on_reused_leaf() {
        let seed = [0x42u8; 32];
        let slot = 1_975_601u64;
        let (pk, _) = derive_otpk(&seed, slot, 0, 12);
        let b1 = [0xA1u8; 32];
        let b2 = [0xB2u8; 32];
        let b_evil = [0xE3u8; 32];
        let (s1, _) = ax_sign(&seed, slot, 0, &b1, 12, 186);
        let (s2, _) = ax_sign(&seed, slot, 0, &b2, 12, 186);
        let forged = forge_third_vote(slot, 0, &b1, &s1, &b2, &s2, &b_evil, 12, 186, 2_000_000);
        assert!(forged.is_some(), "expected forgery within 2M attempts for L=12, T=186");
        let (fsig, _, _) = forged.unwrap();
        assert!(ax_verify(&pk, slot, 0, &b_evil, &fsig, 12, 186));
    }

    #[test]
    fn ax_safe_jump_prevents_collision() {
        for delta_slots in [1u64, 5, 25] {
            let base_slot = 2_000_000u64;
            let primary_max_leaf = (base_slot + delta_slots) * AX_KEYS_PER_SLOT + (AX_KEYS_PER_SLOT - 1);
            let standby_min_leaf = (base_slot + delta_slots + 1) * AX_KEYS_PER_SLOT;
            assert!(standby_min_leaf > primary_max_leaf);
        }
    }
}
