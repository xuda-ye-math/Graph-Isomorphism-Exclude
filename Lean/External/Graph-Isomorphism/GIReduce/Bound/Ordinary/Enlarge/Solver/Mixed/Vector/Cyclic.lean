module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.State
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Budget

@[expose] public section

/-!
# The cyclic terminal inside a reached homogeneous task

When the lifted kernel has a cyclic normal subgroup of small
index, the whole group is affordable as a terminal top. Only
its index is charged to the primitive increment. The full order
is charged to the ordinary ambient allowance.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Mixed.Vector

open GI.Tasks GI.Height GI.Bound GI.Simple GI.Abelian.Preliminary

variable {K J : Type} [Group K] [Finite K] [Group J] [Finite J]
    {P Q : Type} [Finite P] [Finite Q] {p u b w n t d A : ℕ}

variable {L : Type} [Group L] [Group P]
    (π : L →* P) (D : Subgroup π.ker)

theorem kernel_index : π.ker.index ≤ Nat.card P := by
  rw [Subgroup.index_eq_card,Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv]
  exact π.range.card_le_card_group

theorem product_log (m n : ℕ) :
    Nat.clog 2 (m*n) ≤ Nat.clog 2 m + Nat.clog 2 n := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

omit [Group K] [Finite K] in
theorem top_order (hk : Nat.card π.ker ≤ Nat.card K) :
    Nat.clog 2 (Nat.card L) ≤ Nat.clog 2 (Nat.card P) + Nat.clog 2 (Nat.card K) := by
  rw [← Subgroup.index_mul_card π.ker]
  exact (Nat.clog_mono_right _ (Nat.mul_le_mul (kernel_index π) hk)).trans (product_log _ _)

theorem cyclic_index :
    Nat.clog 2 (D.map π.ker.subtype).index ≤ Nat.clog 2 (Nat.card P) + Nat.clog 2 D.index := by
  rw [Subgroup.index_map_subtype,Nat.mul_comm]
  exact (Nat.clog_mono_right _ (Nat.mul_le_mul_right _ (kernel_index π))).trans
    (product_log _ _)

variable {j : Internal d} {R : Frame j} {e : ℕ} {T : Raised.Plan}
    (h : Reached R e (state K P p u w n t)) (models : GI.CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (budget : Budget T e)
include h models estimates budget

theorem terminal_order (hk : Nat.card π.ker ≤ Nat.card K) :
    Nat.clog 2 (Nat.card L) ≤
      R.scale * (Raised.increase T.depth).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  have ht : Nat.clog 2 (Nat.card P) ≤ R.topLog + CurrentTop.parameter d j.measure ^ T.depth :=
    Reached.top h models estimates budget
  have hl : Nat.clog 2 (Nat.card K) ≤ R.maxLog := h.localOrder
  apply (top_order π hk).trans
  apply le_trans _ (Nat.mul_le_mul_left R.scale (Raised.increase_eval j T.depth))
  rw [Nat.mul_add,Nat.mul_one]
  have hs := Nat.le_mul_of_pos_left (CurrentTop.parameter d j.measure ^ T.depth)
    (show 0 < R.scale from Nat.succ_pos _)
  unfold Frame.scale at *
  omega

theorem terminal_index_wide (hp : 1 < p)
    (hu : Nat.clog 2 D.index ≤ CurrentTop.allowance d (u+1)) :
    Nat.clog 2 (D.map π.ker.subtype).index ≤
      R.topLog + CurrentTop.parameter d j.measure ^ T.depth := by
  have hA := factor_pos d e
  let x := state K P p u w n t
  have h₀ : u ≤ factor d e * x.mass :=
    (bits_large hp u).trans (Nat.le_mul_of_pos_left _ hA)
  have hw : u+1 ≤ x.weight (factor d e) := by unfold State.weight; omega
  have hb := hw.trans ((x.weight_le _).trans (Reached.full_cost h models estimates))
  exact Reached.terminal_wide h models estimates budget hb
    ((cyclic_index π D).trans (Nat.add_le_add_left hu _))

theorem terminal_index (hp : 1 < p)
    (hu : Nat.clog 2 D.index ≤ 64 * CurrentTop.eta d * Nat.clog 2 (u+1)) :
    Nat.clog 2 (D.map π.ker.subtype).index ≤
      R.topLog + CurrentTop.parameter d j.measure ^ T.depth := by
  have hA := factor_pos d e
  let x := state K P p u w n t
  have h₀ : u ≤ factor d e * x.mass :=
    (bits_large hp u).trans (Nat.le_mul_of_pos_left _ hA)
  have hw : u+1 ≤ x.weight (factor d e) := by unfold State.weight; omega
  have hb := hw.trans ((x.weight_le _).trans (Reached.full_cost h models estimates))
  exact Reached.terminal h models estimates budget hb
    ((cyclic_index π D).trans (Nat.add_le_add_left hu _))

end GI.Faithful.Ordinary.Frame.Mixed.Vector
