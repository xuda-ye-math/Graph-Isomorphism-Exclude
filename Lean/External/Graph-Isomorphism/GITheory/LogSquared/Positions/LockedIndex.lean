module

public import GITheory.LogSquared.Positions.LockedRow
public import GITheory.LogSquared.Positions.UpperOrbit
public import GITheory.LogSquared.Positions.ImageTest

@[expose] public section

/-!
# Cost of one heavy kernel test in a locked row
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup


namespace Mixed
variable {G I Q : Type} [Group G] [Group Q] (A : Named G I) (f : G →* Q)
    [∀ i, Finite (A.E i)] {r : ℕ} (hw : ∀ i, A.width i ≤ r)
include hw

theorem kernel_bound (i : I) : (kernel A i).index ≤ 2^(r^2) := by
  have : Finite (A.V i) := Module.finite_of_finite (A.E i)
  have : Finite (A.V i ≃ₗ[A.E i] A.V i) := Finite.of_injective
    (fun g : A.V i ≃ₗ[A.E i] A.V i => (g : A.V i → A.V i))
    (fun _ _ h => LinearEquiv.ext (congrFun h))
  rw [kernel,← Test.matrix_ker,index_ker]
  exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
    ((Upper.matrix_card A i).trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_left (hw i) _)))

theorem test_index (x : A.Frame) (hx : A.length x ≤ 4*r) (j : Option I) :
    (testRow A f x j).index ≤ 2^(5*r^2) * Nat.card f.range := by
  have h : (locked A f x).index ≤ 2^(4*r^2) * Nat.card f.range := by
    unfold locked
    apply index_inf_le.trans
    rw [index_ker]
    exact Nat.mul_le_mul_right _ ((A.row_index hw x).trans (Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left r hx).trans (by apply le_of_eq; ring))))
  cases j with
  | none => exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by decide))))
  | some i =>
    refine index_inf_le.trans ((Nat.mul_le_mul h (kernel_bound A hw i)).trans ?_)
    rw [mul_right_comm,← pow_add,show 4*r^2+r^2 = 5*r^2 by ring]

end Mixed

end GI.LogSquared.Positions
end

