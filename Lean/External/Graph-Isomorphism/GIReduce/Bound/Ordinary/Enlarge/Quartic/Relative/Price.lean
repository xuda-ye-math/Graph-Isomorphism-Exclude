module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Cells
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Charge

@[expose] public section

/-!
# Counting a homogeneous table on an arbitrary cover

The number of rows is at most the fourth power of the normalized
dimension. Only the individual local solves use the quartic scale.
The label traversal and scalar recovery have polynomial cost.
-/

namespace GI.Vector.Homogeneous.Terminal.Principal

open GI.Faithful GI.Faithful.Ordinary.TopPrincipal GI.Bound GI.Tables GI.Quartic
open GI.Vector.Affine.Frame.Coordinate

variable {p d n ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : Affine.Frame.{0,0} p P d} (T : LocalTable M ℓ k) (hz : M.Bounds n)

include hz in
theorem allowance : T.plan.chart.allowance ≤ n^105 := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have nc := T.rows.trans ((Nat.pow_le_pow_left (weight hz) 4).trans_eq (pow_mul _ 6 4).symm)
  have nw := Size.mul nc (Size.plus h₂ h₁ (Size.mul (Size.one h₂) hz.gens))
  have nt := Size.mul (Size.one h₂) (Size.mul nc (Size.plus h₂ nw (Size.mul nw nw)))
  have ns := Size.mul nw (Size.plus h₂ nc h₁)
  have nl := Size.plus h₂ (Size.mul hz.degree hz.degree) h₁
  rw [← sq] at nl
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂ nt nc) ns) nl

include hz in
theorem cells : T.engine.calls ≤ n^48 :=
  T.calls.trans ((Nat.pow_le_pow_left (weight hz) _).trans_eq (pow_mul _ 6 8).symm)

include hz in
theorem overhead : Fourth.structureCharge T.engine ≤ n^211 := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have nl := Size.plus h₂ (Size.mul hz.degree hz.degree) h₁
  have nt := Size.plus h₂ (Size.mul hz.width hz.width) h₁
  rw [← sq] at nl nt
  have na := Size.mul (cells T hz) (Size.plus h₂ nl hz.gens)
  have nb := Size.mul nl (Size.mul (Size.one h₂) nt)
  have nc := (Nat.pow_le_pow_left (Size.plus h₂ hz.dimension h₁) 30).trans_eq
    (pow_mul _ _ 30).symm
  exact Size.plus h₂ (Size.plus h₂ na nb) nc

def perCell := (localPrice.substitute ⟨0,3⟩).plus ⟨0,105⟩

def localWork := ((Monomial.mk 0 49).product perCell).plus ⟨0,211⟩

variable (U : LocalTable M (20282 * CurrentTop.eta d) M.dimension)

include hz in
theorem cell_limit (hd : 5 ≤ d) (hw : 0 < M.action.weight) :
    localBudget M.action.weight (20282 * CurrentTop.eta d) M.dimension + U.plan.chart.allowance ≤
      perCell.eval (workScale d) n := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have hn := h₂.trans (Nat.le_self_pow (by decide : 3 ≠ 0) n)
  rw [perCell]
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  rw [Monomial.substitute_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  refine Nat.add_le_add (localBudget_le hd hw hn ?_ ?_) (allowance U hz)
  · rw [← pow_mul]
    exact weight hz
  rw [← pow_mul]
  exact hz.dimension

include hz in
theorem fee (hd : 5 ≤ d) (hw : 0 < M.action.weight) (x : M.VectorPair) :
    Fourth.fee U.engine x ≤ localWork.eval (workScale d) n := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h := Nat.add_le_add U.engine.limit (U.engine.entryWork_bound x)
  rw [Nat.add_comm _ (U.engine.calls * _),← Nat.succ_mul] at h
  rw [localWork]
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  rw [Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  apply Nat.add_le_add _ (overhead U hz)
  exact h.trans (Nat.mul_le_mul (Size.plus h₂ (cells U hz)
    (Size.one ((by decide : 1 ≤ 2).trans h₂))) (cell_limit hz U hd hw))

end GI.Vector.Homogeneous.Terminal.Principal
