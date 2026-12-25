module

public import GITheory.LogSquared.Positions.Probes
public import GITheory.LogSquared.Positions.Conjugacy

@[expose] public section

/-!
# Counting every tested row and its full right transversal
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Named.Catalogue
variable {G I : Type} [Group G] {A : Named G I} (D : A.Catalogue)
    [Fintype I] [DecidableEq I] [∀ i, Finite (A.E i)]
    {r : ℕ} (hw : ∀ i, A.width i ≤ r) (hk : Fintype.card I ≤ 2^r)

def rowConstant (m : ℕ) : ℕ := 4 * (4 + (m+2)/3)

include hw hk in
theorem rows_bound (m : ℕ) : (D.rows r m).length ≤ 2^((2*r+2)*(4*r+m)) := by
  rw [mul_add,pow_add]
  exact (D.rows_length r m).trans (Nat.mul_le_mul (D.size hw hk _) (D.size hw hk _))

include hw hk in
theorem transversal_sum (m : ℕ) (hr : 3 ≤ r) :
    ((D.rows r m).map fun x => (A.row x).index).sum ≤ 2^(rowConstant m*r^2) := by
  let l := (D.rows r m).map fun x => (A.row x).index
  have h : ∀ k ∈ l, k ≤ 2^(r*(4*r+m)) := by
    intro k hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact (A.row_index hw x).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left r (A.allowed_length ((D.rows_iff _ _ _).mp hx))))
  have hs := List.sum_le_length_nsmul l _ h
  rw [smul_eq_mul,show l.length = (D.rows r m).length from List.length_map _] at hs
  refine hs.trans ((Nat.mul_le_mul_right _ (D.rows_bound hw hk m)).trans ?_)
  rw [← pow_add,← add_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (4*r)*((4+(m+2)/3)*r) := by
      apply Nat.mul_le_mul (by omega)
      rw [add_mul]
      exact Nat.add_le_add_left ((show m ≤ (m+2)/3*3 by omega).trans
        (Nat.mul_le_mul_left _ hr)) _
    _ = rowConstant m*r^2 := by unfold rowConstant; ring

include hw hk in
theorem frame_search [Finite G] (m : ℕ) (hr : 3 ≤ r) (k : ℕ) (hm : Nat.card G ≤ 2^k) :
    A.generated k (D.frames (4*r)) = A.core r ∧
    (A.core r).Normal ∧
    (∀ x, x ∈ D.rows r m ↔ A.allowed r m x) ∧
    (D.frames (4*r)).length ≤ 2^(12*r^2) ∧
    ((D.rows r m).map fun x => (A.row x).index).sum ≤ 2^(rowConstant m*r^2) := by
  refine ⟨D.join r k hm,inferInstance,D.rows_iff r m,?_,D.transversal_sum hw hk m hr⟩
  apply (D.size hw hk _).trans
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (3*r)*(4*r) := Nat.mul_le_mul_right _ (by omega)
    _ = 12*r^2 := by ring

end Named.Catalogue

end GI.LogSquared.Positions
end

