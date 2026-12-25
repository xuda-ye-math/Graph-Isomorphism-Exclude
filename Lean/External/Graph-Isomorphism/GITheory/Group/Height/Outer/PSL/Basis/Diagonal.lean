module

public import GITheory.Group.Height.Outer.PSL.Basis.Oriented
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Recovering coordinates from a diagonal pairing

A separating family of functionals proves independence. Once the number
of vectors is the dimension, it also detects all the coordinate lines.
-/

namespace GI.Height.OuterBudget.Star

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]

theorem independent (u : ι → V) (p : ι → Module.Dual F V)
    (diag : ∀ i j, p i (u j) = 0 ↔ i ≠ j) :
    LinearIndependent F u := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have e := congrArg (p i) h
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
  · exact (mul_eq_zero.mp e).resolve_right fun hz => (diag i i).mp hz rfl
  · intro j _ hi
    rw [(diag i j).mpr hi.symm,mul_zero]

theorem diagonal_basis (u : ι → ι → F) (p : ι → Module.Dual F (ι → F))
    (diag : ∀ i j, p i (u j) = 0 ↔ i ≠ j) :
    ∃ B : Module.Basis ι F (ι → F), ∀ i, B i = u i := by
  classical
  refine ⟨basisOfPiSpaceOfLinearIndependent (independent u p diag),?_⟩
  intro i
  rw [coe_basisOfPiSpaceOfLinearIndependent]

theorem axis_functional (B : Module.Basis ι F V) (p : Module.Dual F V)
    (i : ι) (off : ∀ j, j ≠ i → p (B j) = 0) (v : V) :
    p v = B.repr v i * p (B i) := by
  have e := congrArg p (B.sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul] at e
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
  · exact e.symm
  intro j _ hj
  rw [off j hj,mul_zero]

theorem axis_vector (B : Module.Basis ι F V) (p : ι → Module.Dual F V)
    (diag : ∀ i j, p i (B j) = 0 ↔ i ≠ j)
    (i : ι) (v : V) (off : ∀ j, j ≠ i → p j v = 0) :
    v = B.repr v i • B i := by
  have e := B.sum_repr v
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
  · exact e.symm
  intro j _ hj
  have hv := off j hj
  rw [axis_functional B (p j) j (fun a ha => (diag j a).mpr ha.symm)] at hv
  exact ((mul_eq_zero.mp hv).resolve_right fun hz => (diag j j).mp hz rfl) ▸ zero_smul F (B j)

end GI.Height.OuterBudget.Star
