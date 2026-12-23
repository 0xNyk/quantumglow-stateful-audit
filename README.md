# Quantumglow Stateful Signature Audit (Ax + Tx)

I built this standalone research repository to test stateful hash-based signature failure modes on Solana's post-quantum roadmap and formally verify counter-safety defenses in Lean 4.

Every result below is explicitly labeled as **Directly Measured** (against the published Alpenglow v1.2 specification and compiled Rust/Lean code) or **Modeled** (parameter reconstruction for the unreleased Alpenglow v1.3 draft).

## 1. Alpenglow v1.2 Quantumglow-Ax (Directly Measured)

Source specification: Anza Alpenglow Whitepaper v1.2, Section 5.2 (July 29, 2026):
- Security level: 192-bit (24-byte hashes), Winternitz width `w = 32`, `L = 39` message chains, **952-byte** wire signature (`39 * 24 B + 16 B` grinding nonce).
- Per-slot key schedule: `r = 9` full W-OTS+ keys per 200 ms slot (SIMD-0525), 18,000 slots per epoch (162,000 full keys/epoch).

**What this does and doesn't show.** The forgery needs a validator that has already signed two different messages with one one-time key. In Quantumglow that means it voted for two conflicting blocks in the same slot, which is misbehaviour under any signature scheme. As [one of the authors points out](https://x.com/qkniep/status/2135666391642784191), an attacker can then only add more conflicting votes for the same slot and vote type. Other slots use other keys. So this is a reason to protect against accidental double signing during failover, not a break of `Ax` or of validators that sign once.

Key findings in `crates/ax-failover-poc/`:
- **Exact DP security collapse on reused leaf:** A single 1-slot (200 ms) active/passive failover (`k = 2` signatures on the same leaf) drops 192-bit security to **`2^51.46`** avg (`T = 604`) or **`2^63.21`** avg (`T = 781`). Under a 4-way boot-loop (`k = 4`), `T = 604` drops to **`2^24.39`** avg (`min 2^19.83`).
- **Live verified forgery:** I forged a valid 952-byte, full 39-chain 192-bit `Ax` consensus vote on an attacker-chosen block hash (zero seed access) in **1,114 ms** (`6,914,471` attempts, `ax_verify == true`).
- **200 ms failover chaos matrix (100 trials/mode):** Unprotected (`K = 0`) and `K = delta` suffered `100/100` leaf collisions and `52-53/100` verified forgeries; a monotonic NVMe counter + safe jump (`K_slots >= delta_slots + 1`) achieved **`0/300` collisions and `0/300` forgeries**.

## 2. Alpenglow v1.3 Draft Quantumglow-Tx (Modeled)

Because the Alpenglow v1.3 PDF is not yet public, I modeled the 297-byte counter-based `Quantumglow-Tx` scheme from the published v1.3 draft table (`297 B` signature, `32 B` public key, `20x` sign, `1x` verify, `state: counter`):
- Wire layout (Modeled): `16 * 16 B` chains (128-bit, `n = 16 B`, `L = 16`, `w = 256`) + `32 B` next one-time public key (`pk_{c+1}`) + `4 B` counter + `5 B` grinding nonce = **297 bytes**.

Key findings in `crates/tx-retry-poc/`:
- **Exact DP security collapse (100 random `k = 2` dropped-tx retry pairs):**
  - `T = 2,040` (mean target sum): 128-bit collapses to **`2^29.46` avg** (median `2^29.38`, min `2^20.99`, max `2^40.77`), with **36% of pairs <= `2^28`** hashes.
  - `T = 2,650` (fast-verify target sum): 128-bit collapses to **`2^33.13` avg** (median `2^33.25`, min `2^24.89`, max `2^40.82`), with **4% of pairs <= `2^28`** hashes.
- **Live verified 297 B dropped-tx retry forgery (zero seed access):** Simulating a 200 ms slot fee-bump retry (`tx_A` at 1,000 micro-lamports, `tx_B` at 50,000 micro-lamports signed at the same counter `c = 1005`, exact DP `2^26.86`), I forged a valid **297-byte** signature on an attacker-chosen drain transaction AND hijacked `pk_{c+1}` in **516 ms** (`42,542,639` attempts, `82.45 MH/s` on 8 CPU threads, `qtx_verify == true`).
- **100-trial evil-RPC counter rollback simulation (`T = 2,040`):**
  - `unprotected_rpc_trusted`: `100/100` counter collisions, avg post-collision DP `2^29.16`, `11/100` forged live within a fast 20M-attempt per-trial cap.
  - `monotonic_se_counter` (local NVMe/Secure Element counter persisted before signing): **`0/100` collisions, `0/100` forgeries**.
  - `hybrid_stateless_fallback` (SHRINCS-style stateless PQ fallback on retry/rollback): **`0/100` collisions, `0/100` forgeries**.

## 3. Lean 4 Formal Verification (Directly Verified, Lean 4.36.0)

Both Lean modules build cleanly with **exit 0, 0 `sorry`, and 0 custom axioms** (only standard `propext`, `Quot.sound`, and `Classical.choice`):

- `lean/AxFailoverSafety.lean` (8 theorems): proves that keys are never shared if the standby skips to at least `delta_slots + 1` slots after the last replicated slot, chained multi-failover disjointness, NVMe counter lower bound, and 18,000-slot epoch budget safety.
  > **Correction, December 24, 2026.** Earlier versions gave the safe jump as `K >= delta_slots * r + 1` single keys. That is too short. The last replicated key can be the first of its slot, and the primary may have used the other eight too. The bound in single keys is `delta_slots * r + r`. `leaf_unit_jump_reuses_a_key` proves the counterexample. The Rust test always used whole slots, so its results stand.
- `lean/TxCounterSafety.lean` (6 theorems): proves that a signer which ignores the RPC counter can't be rolled back by it, two-step retry non-collision, that a dropped transaction can be retried safely with a larger counter (the stateless fallback is assumed safe, not proved), naive same-counter retry unsafety, and disjointness + within-lane monotonicity of `K`-way windowed parallel-slot partitioning (`laneCounter(K, i, m) = i + m * K`).

## 4. Reproduce Locally

```bash
# Run fast Rust unit tests (both crates, ~0.4s)
cargo test --release

# Run full Modeled Quantumglow-Tx 297 B retry forgery + 100-trial evil-RPC matrix
cargo run --release -p tx-retry-poc

# Run Alpenglow v1.2 Quantumglow-Ax 952 B failover forgery + chaos matrix
cargo run --release -p ax-failover-poc

# Verify all 14 Lean 4.36.0 theorems
cd lean && lake build
```

## License

MIT
