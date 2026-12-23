/-
  AxFailoverSafety.lean
  Formal verification of the monotonic +K failover-jump defense for
  Solana Quantumglow Ax (Alpenglow XMSS / W-OTS+ stateful consensus vote signatures).

  Primary-source parameters (Anza Alpenglow Whitepaper v1.2, Section 5.2, July 29, 2026):
  - Slot duration: 200 ms (SIMD-0525)
  - Full W-OTS+ one-time keys reserved per slot: r = 9
  - Epoch length in Ax key table: 18,000 slots (162,000 full W-OTS+ keys/epoch)

  Zero sorry, zero custom axioms.
-/

namespace AxFailoverSafety

/-- Constant: 9 full W-OTS+ keys reserved per 200 ms slot in Alpenglow v1.2 Section 5.2. -/
def axKeysPerSlot : Nat := 9

/-- Constant: 18,000 slots per epoch in the Alpenglow v1.2 Section 5.2 Ax key table. -/
def axEpochSlots : Nat := 18000

/-- Linear leaf index for Ax slot-indexed key schedule: leaf(slot, role) = 9 * slot + role. -/
def axLeaf (slot role : Nat) : Nat :=
  axKeysPerSlot * slot + role

/--
  Theorem 1 (Core Failover Jump Disjointness):
  Suppose no primary leaf exceeds last_rep + delta_slots * r. This does NOT follow from a
  replication lag of delta_slots slots, because last_rep can be the first of its slot's r
  leaves (see leaf_unit_jump_reuses_a_key). Use Theorem 4 for the Ax schedule. If the bound holds and the standby jumps by K >= delta_slots * r + 1
  (so leaf_standby >= last_rep + K), then leaf_standby > leaf_primary strictly.
-/
theorem failover_jump_strictly_disjoint
    (last_rep delta_slots r K leaf_primary leaf_standby : Nat)
    (h_primary : leaf_primary <= last_rep + delta_slots * r)
    (h_standby : last_rep + K <= leaf_standby)
    (h_jump : delta_slots * r + 1 <= K) :
    leaf_primary < leaf_standby := by
  omega

/--
  Theorem 2 (Zero W-OTS+ Leaf Reuse Under Safe Jump):
  Under the hypotheses of Theorem 1, no leaf signed by the crashed primary can equal
  any leaf signed by the standby after the +K failover jump.
-/
theorem no_leaf_reuse_under_safe_jump
    (last_rep delta_slots r K leaf_primary leaf_standby : Nat)
    (h_primary : leaf_primary <= last_rep + delta_slots * r)
    (h_standby : last_rep + K <= leaf_standby)
    (h_jump : delta_slots * r + 1 <= K) :
    leaf_primary ≠ leaf_standby := by
  omega

/--
  Theorem 3 (Tightness of K = delta_slots * r + 1 under the bound assumed in Theorem 1).
  For the Ax schedule that jump is too short, see leaf_unit_jump_reuses_a_key:
  A jump of K = delta_slots * r is NOT sufficient: there exist valid primary and standby
  leaf indices that collide (leaf_primary = leaf_standby), enabling 2-message W-OTS+ forgery.
-/
theorem minimal_safe_jump_tight (last_rep delta_slots r : Nat) :
    ∃ leaf_primary leaf_standby : Nat,
      leaf_primary <= last_rep + delta_slots * r ∧
      last_rep + delta_slots * r <= leaf_standby ∧
      leaf_primary = leaf_standby := by
  exact ⟨last_rep + delta_slots * r, last_rep + delta_slots * r,
         Nat.le_refl _, Nat.le_refl _, rfl⟩

/--
  Theorem 4 (Ax Per-Slot Key Schedule Disjointness, r = 9):
  In Anza's Ax schedule (9 W-OTS+ keys per 200 ms slot, role < 9), if the primary signs
  at most up to slot_rep + delta_slots before crashing and the standby jumps to
  slot_standby >= slot_rep + K_slots with K_slots >= delta_slots + 1, then EVERY
  standby leaf strictly exceeds EVERY primary leaf regardless of vote role.
-/
theorem ax_slot_schedule_disjoint
    (slot_rep delta_slots K_slots slot_p role_p slot_s role_s : Nat)
    (h_rp : role_p < axKeysPerSlot)
    (h_rs : role_s < axKeysPerSlot)
    (h_sp : slot_p <= slot_rep + delta_slots)
    (h_ss : slot_rep + K_slots <= slot_s)
    (h_k  : delta_slots + 1 <= K_slots) :
    axLeaf slot_p role_p < axLeaf slot_s role_s := by
  unfold axLeaf axKeysPerSlot at *
  omega

/--
  Theorem 4b (A jump of delta_slots * r + 1 leaves is too short for the Ax schedule):
  The last replicated leaf is role 0 of slot 5 and the lag is 0 slots, so the primary may
  still sign role 1 of slot 5. A standby that jumps 0 * 9 + 1 leaves signs that same leaf.
-/
theorem leaf_unit_jump_reuses_a_key :
    ∃ slot_p role_p : Nat, slot_p <= 5 + 0 ∧ role_p < axKeysPerSlot ∧
      axLeaf slot_p role_p = axLeaf 5 0 + (0 * axKeysPerSlot + 1) :=
  ⟨5, 1, by decide, by decide, by decide⟩

/--
  Theorem 5 (Monotonic Multi-Failover Interval Disjointness):
  Across two consecutive failovers (node A -> node B -> node C), if each standby advances
  past the previous node's worst-case un-replicated ceiling by at least 1 leaf, then node A's
  leaves are strictly below node B's leaves and strictly below node C's leaves.
-/
theorem multi_failover_chain_disjoint
    (rep_ab rep_bc delta_ab delta_bc r K_ab K_bc leaf_a leaf_b leaf_c : Nat)
    (h_a   : leaf_a <= rep_ab + delta_ab * r)
    (h_b1  : rep_ab + K_ab <= leaf_b)
    (h_b2  : leaf_b <= rep_bc + delta_bc * r)
    (h_c   : rep_bc + K_bc <= leaf_c)
    (h_kab : delta_ab * r + 1 <= K_ab)
    (h_kbc : delta_bc * r + 1 <= K_bc) :
    leaf_a < leaf_b ∧ leaf_b < leaf_c ∧ leaf_a < leaf_c := by
  omega

/--
  Theorem 6 (Hardware / NVMe Monotonic Counter Lower Bound):
  If a validator persists a monotonic counter c_nvme >= last_signed before signing and
  a standby initializes its counter to max(c_nvme, last_rep + K) with K >= delta_slots * r + 1,
  then even when c_nvme lags behind in-RAM signing by up to delta_slots * r, the standby
  strictly avoids leaf reuse. Like Theorem 1, this assumes that no primary leaf exceeds
  last_rep + delta_slots * r. For the Ax schedule use K >= delta_slots * r + r.
-/
theorem nvme_counter_plus_jump_safe
    (last_rep c_nvme delta_slots r K leaf_primary leaf_standby : Nat)
    (h_primary : leaf_primary <= last_rep + delta_slots * r)
    (h_standby : Nat.max c_nvme (last_rep + K) <= leaf_standby)
    (h_jump : delta_slots * r + 1 <= K) :
    leaf_primary < leaf_standby := by
  have h1 : last_rep + K <= Nat.max c_nvme (last_rep + K) := Nat.le_max_right _ _
  omega

/--
  Theorem 7 (Epoch Key-Budget Safety Under m Failovers):
  Under an Ax epoch of 18,000 slots, if a validator consumes used_slots normal slots plus
  m failover jumps of K_slots each, and used_slots + m * K_slots <= 18,000, then total
  consumed W-OTS+ leaves stay within the 162,000-key epoch capacity.
-/
theorem epoch_capacity_bound
    (used_slots m K_slots : Nat)
    (h_fit : used_slots + m * K_slots <= axEpochSlots) :
    axKeysPerSlot * (used_slots + m * K_slots) <= axKeysPerSlot * axEpochSlots := by
  unfold axKeysPerSlot axEpochSlots at *
  omega

end AxFailoverSafety

#print axioms AxFailoverSafety.failover_jump_strictly_disjoint
#print axioms AxFailoverSafety.no_leaf_reuse_under_safe_jump
#print axioms AxFailoverSafety.minimal_safe_jump_tight
#print axioms AxFailoverSafety.ax_slot_schedule_disjoint
#print axioms AxFailoverSafety.leaf_unit_jump_reuses_a_key
#print axioms AxFailoverSafety.multi_failover_chain_disjoint
#print axioms AxFailoverSafety.nvme_counter_plus_jump_safe
#print axioms AxFailoverSafety.epoch_capacity_bound
