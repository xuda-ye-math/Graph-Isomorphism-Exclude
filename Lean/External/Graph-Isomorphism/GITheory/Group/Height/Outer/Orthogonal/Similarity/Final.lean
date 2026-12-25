module

public import GITheory.Group.Height.Outer.Orthogonal.Similarity.Cross

@[expose] public section

/-!
# Similarities from preservation of the isotropic cone

A semilinear additive bijection of a nonsingular isotropic quadratic
space preserves the form up to a single nonzero scalar if it preserves
the cone in both directions, provided the field has at least four
elements or the dimension is at least five. In dimension one the
value on a single basis vector determines the scalar.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap Module

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
  {R : QuadraticForm F Z} [Finite Z]

theorem Cone.line_value (hr : R.polarBilin.Nondegenerate) (hd : finrank F Z = 1)
    {u : Z} (hu : u ≠ 0) : R u ≠ 0 := by
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  have ht : Submodule.span F {u} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hu).trans hd.symm)
  intro he
  apply hu
  apply hr.1
  intro z
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp
    (show z ∈ Submodule.span F {u} by rw [ht]; trivial)
  rw [polarBilin_apply_apply,polar_smul_right,polar_self,he,smul_zero,smul_zero]

theorem similarity_one (hr : Regular R) (hd : finrank F Z = 1) (σ : RingAut F)
    (A : Z ≃+ Z) (hA : ∀ (a : F) (x : Z), A (a • x) = σ a • A x) :
    ∃ m : F, m ≠ 0 ∧ ∀ x, R (A x) = m * σ (R x) := by
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  have : Nontrivial Z := finrank_pos_iff.mp (by omega : 0 < finrank F Z)
  obtain ⟨u,hu⟩ := exists_ne (0 : Z)
  have h₁ := (map_ne_zero_iff _ σ.injective).mpr (Cone.line_value hr.nondeg hd hu)
  have h₂ := Cone.line_value hr.nondeg hd ((map_ne_zero_iff _ A.injective).mpr hu)
  have ht : Submodule.span F {u} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hu).trans hd.symm)
  refine ⟨R (A u) / σ (R u),div_ne_zero h₂ h₁,fun x => ?_⟩
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp
    (show x ∈ Submodule.span F {u} by rw [ht]; trivial)
  rw [hA,QuadraticMap.map_smul,QuadraticMap.map_smul,smul_eq_mul,smul_eq_mul,map_mul,map_mul,
    mul_left_comm (_ / _),div_mul_cancel₀ _ h₁]

variable [Finite F]

theorem similarity_of_isotropic (hr : R.radical = ⊥)
    (hs : 3 < Nat.card F ∨ 5 ≤ finrank F Z) (hi : ∃ x ≠ 0, R x = 0)
    (σ : RingAut F) (A : Z ≃+ Z) (hA : ∀ (a : F) (x : Z), A (a • x) = σ a • A x)
    (h : ∀ x, R (A x) = 0 ↔ R x = 0) :
    ∃ m : F, m ≠ 0 ∧ ∀ x, R (A x) = m * σ (R x) := by
  obtain ⟨x,hx,hq⟩ := hi
  obtain ⟨P⟩ := plane_of_isotropic hr hx hq
  exact ⟨_,Cone.multiplier_ne P h,Cone.multiplier hr P hs hA h⟩

theorem similarity (hr : Regular R) (hsize : 16 < Nat.card F ∨ 5 ≤ finrank F Z)
    (hiso : ∃ x ≠ 0, R x = 0) (σ : RingAut F) (A : Z ≃+ Z)
    (hA : ∀ (a : F) (x : Z), A (a • x) = σ a • A x)
    (h : ∀ x, R (A x) = 0 ↔ R x = 0) :
    ∃ m : F, m ≠ 0 ∧ ∀ x, R (A x) = m * σ (R x) :=
  similarity_of_isotropic hr.radical (by omega) hiso σ A hA h

end GI.Height.OuterBudget.Quad
