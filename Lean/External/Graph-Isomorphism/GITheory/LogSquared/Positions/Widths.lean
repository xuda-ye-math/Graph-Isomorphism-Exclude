module

public import GITheory.LogSquared.Positions.Rows
public import GITheory.Abelian.Heavy.Normalizer.Dimension

@[expose] public section

/-!
# Field-sensitive bounds for the marks and row indices
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Named
variable {G I : Type} [Group G] (A : Named G I)

def width (i : I) := finrank (A.E i) (A.V i) * Nat.clog 2 (Nat.card (A.E i))

variable [∀ i, Finite (A.E i)]

theorem vector_size (i : I) : Nat.card (A.V i) ≤ 2 ^ A.width i :=
  let _ : Finite (A.V i) := Module.finite_of_finite (A.E i)
  GI.Abelian.Heavy.Normalizer.card_dimension (A.E i) (A.V i)

theorem form_size (i : I) : Nat.card (A.covectors i) ≤ 2 ^ A.width i := by
  let _ : Finite (A.covectors i) := Module.finite_of_finite (A.E i)
  have h := GI.Abelian.Heavy.Normalizer.card_dimension (A.E i) (A.covectors i)
  rw [Subspace.dual_finrank_eq] at h
  exact h

variable {r : ℕ} (hw : ∀ i, A.width i ≤ r)

include hw in
theorem row_index (x : A.Frame) : (A.row x).index ≤ 2^(r * A.length x) := by
  rw [row_eq,length,pow_mul,pow_add]
  apply Subgroup.index_inf_le.trans
  apply Nat.mul_le_mul
  · apply Tests.count
    rintro ⟨i,v⟩
    have : Finite (A.V i) := Module.finite_of_finite (A.E i)
    exact (GI.Selection.index_stabilizer (A.action i).vectors v).trans
      ((A.vector_size i).trans (Nat.pow_le_pow_right (by decide) (hw i)))
  · apply Tests.count
    rintro ⟨i,f⟩
    have : Finite (A.covectors i) := Module.finite_of_finite (A.E i)
    exact (GI.Selection.index_stabilizer (Movement.dual (A.action i)).vectors f).trans
      ((A.form_size i).trans (Nat.pow_le_pow_right (by decide) (hw i)))

end Named

end GI.LogSquared.Positions
end

