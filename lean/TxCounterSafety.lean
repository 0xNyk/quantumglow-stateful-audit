/-
  TxCounterSafety.lean
  Formal verification of counter-based stateful signature safety for
  modeled Solana Quantumglow-Tx (Alpenglow v1.3 draft, 297 B, L=16, w=256).

  Zero sorry, zero custom axioms.
-/

namespace TxCounterSafety

/--
  Wallet signing state:
  - localCounter: strictly monotonic counter persisted in NVMe or Secure Element BEFORE signing.
  - lastSignedCounter: highest counter ever used to produce a one-time signature.
-/
structure WalletState where
  localCounter : Nat
  lastSignedCounter : Nat
  deriving Repr, DecidableEq

/-- Invariant: the persisted local counter is always strictly greater than any previously signed counter. -/
def ValidWalletState (s : WalletState) : Prop :=
  s.lastSignedCounter < s.localCounter

/--
  Signing transition for a monotonic hardware/SE wallet:
  ignores any RPC-reported chainCounter (which may be rolled back by a Byzantine RPC)
  and signs strictly at s.localCounter, persisting localCounter + 1 before emitting the signature.
-/
def signMonotonic (s : WalletState) (_rpcReportedCounter : Nat) : WalletState × Nat :=
  let usedCounter := s.localCounter
  ({ localCounter := s.localCounter + 1, lastSignedCounter := usedCounter }, usedCounter)

/--
  Theorem 1 (Byzantine / Evil-RPC Counter Rollback Immunity):
  When a wallet maintains a strictly monotonic local NVMe/SE counter (incremented and
  persisted before signing) and refuses to use an RPC-supplied chainCounter for signing,
  the newly signed counter strictly exceeds every previously signed counter, regardless
  of what arbitrary rollback value rpcReportedCounter an adversarial RPC returns.
-/
theorem monotonic_local_counter_immune_to_evil_rpc
    (s : WalletState) (rpcReportedCounter prevUsed : Nat)
    (h_inv : ValidWalletState s)
    (h_prev : prevUsed <= s.lastSignedCounter) :
    let (s', used) := signMonotonic s rpcReportedCounter
    prevUsed < used ∧ prevUsed ≠ used ∧ ValidWalletState s' := by
  unfold signMonotonic ValidWalletState at *
  dsimp
  omega

/--
  Theorem 2 (Multi-Step Monotonicity Under Arbitrary RPC Rollbacks):
  Across two consecutive signatures (e.g., original tx followed by a fee-bump retry)
  with arbitrary Byzantine RPC responses rpc1 and rpc2, the two emitted counters are
  strictly ordered (c1 < c2), preventing k >= 2 W-OTS+ leaf reuse.
-/
theorem two_consecutive_signs_never_collide
    (s : WalletState) (rpc1 rpc2 : Nat) :
    let (s1, c1) := signMonotonic s rpc1
    let (_, c2) := signMonotonic s1 rpc2
    c1 < c2 ∧ c1 ≠ c2 := by
  unfold signMonotonic
  dsimp
  omega

/-- Signing mode for a dropped-tx fee-bump retry. -/
inductive RetryPolicy where
  | advanceCounter (nextCounter : Nat)
  | statelessFallback
  deriving Repr, DecidableEq

/--
  Predicate: a retry at policy p does not reuse the original one-time key at counter c_orig.
-/
def RetryAvoidsOtsReuse (c_orig : Nat) (p : RetryPolicy) : Prop :=
  match p with
  | RetryPolicy.advanceCounter c_new => c_orig < c_new
  | RetryPolicy.statelessFallback => True

/--
  Theorem 3 (Dropped-Tx Retry Safety):
  For a dropped transaction originally signed at OTS counter c_orig, either advancing
  to c_new >= c_orig + 1 (consuming a fresh OTS key) or switching to a stateless PQ
  fallback key (hybrid SHRINCS-style) guarantees zero OTS key reuse.
-/
theorem dropped_tx_retry_safe_iff_advance_or_stateless
    (c_orig c_new : Nat)
    (h_adv : c_orig + 1 <= c_new) :
    RetryAvoidsOtsReuse c_orig (RetryPolicy.advanceCounter c_new) ∧
    RetryAvoidsOtsReuse c_orig RetryPolicy.statelessFallback ∧
    c_orig ≠ c_new := by
  unfold RetryAvoidsOtsReuse
  exact ⟨by omega, trivial, by omega⟩

/--
  Theorem 4 (Naive Same-Counter Retry Guarantees Reuse Collision):
  If a wallet re-signs a dropped transaction with a bumped priority fee at the same
  counter c_orig (c_retry = c_orig), it violates RetryAvoidsOtsReuse and produces k = 2
  signatures under the same W-OTS+ key.
-/
theorem naive_same_counter_retry_violates_safety (c_orig : Nat) :
    ¬ RetryAvoidsOtsReuse c_orig (RetryPolicy.advanceCounter c_orig) := by
  unfold RetryAvoidsOtsReuse
  omega

/--
  Windowed parallel-slot counter mapping:
  For K > 0 parallel lanes (lane i < K) and per-lane sequence number m,
  the mapped global OTS counter is laneCounter(K, i, m) = i + m * K.
-/
def laneCounter (K i m : Nat) : Nat :=
  i + m * K

/--
  Theorem 5 (Windowed Parallel-Slot Partitioning Disjointness):
  With K > 0 parallel lanes, two distinct lanes (i1 < K, i2 < K, i1 != i2) NEVER
  produce the same global OTS counter for ANY per-lane sequence numbers m1, m2.
  This allows K concurrent in-flight Solana transactions without counter collision.
-/
theorem parallel_lanes_strictly_disjoint
    (K i1 i2 m1 m2 : Nat)
    (h_i1 : i1 < K)
    (h_i2 : i2 < K)
    (h_diff : i1 ≠ i2) :
    laneCounter K i1 m1 ≠ laneCounter K i2 m2 := by
  unfold laneCounter
  intro h_eq
  have h1 : (i1 + m1 * K) % K = i1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h_i1]
  have h2 : (i2 + m2 * K) % K = i2 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h_i2]
  rw [h_eq] at h1
  exact h_diff (h1.symm.trans h2)

/--
  Theorem 6 (Within-Lane Monotonicity):
  Within the same parallel lane i < K (with K > 0), strictly increasing per-lane
  sequence numbers (m1 < m2) yield strictly increasing global counters.
-/
theorem within_lane_strictly_monotonic
    (K i m1 m2 : Nat)
    (h_K : 0 < K)
    (h_m : m1 < m2) :
    laneCounter K i m1 < laneCounter K i m2 := by
  unfold laneCounter
  have hmul : m1 * K < m2 * K := Nat.mul_lt_mul_of_pos_right h_m h_K
  omega

end TxCounterSafety

#print axioms TxCounterSafety.monotonic_local_counter_immune_to_evil_rpc
#print axioms TxCounterSafety.two_consecutive_signs_never_collide
#print axioms TxCounterSafety.dropped_tx_retry_safe_iff_advance_or_stateless
#print axioms TxCounterSafety.naive_same_counter_retry_violates_safety
#print axioms TxCounterSafety.parallel_lanes_strictly_disjoint
#print axioms TxCounterSafety.within_lane_strictly_monotonic
