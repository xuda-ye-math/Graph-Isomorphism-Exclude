module

public import GITheory.Group.Height.Outer.Geck.Exponential.Matrix
public import GITheory.Group.Height.Outer.Geck.Exponential.Conjugation

@[expose] public section

/-!
# Conjugation on the Geck matrix Lie algebra in characteristic zero

Each simple generator is the exponential of an element of the Lie
algebra. Both signs of that exponent preserve the Lie span under
conjugation. Induction on words gives the full group action.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing IsNilpotent
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type*} [Field K] [CharZero K] {g : Rep b K} {A : Mat b K}

theorem positive_matrix_exp (i : b.support) (a : K) :
    matrix (positive i a) = exp (a • E K i) :=
  (positive_exp i a).trans (exp_cubic a (E_pow_four K i)).symm

theorem negative_matrix_exp (i : b.support) (a : K) :
    matrix (negative i a) = exp (a • F K i) :=
  (negative_exp i a).trans (exp_cubic a (F_pow_four K i)).symm

omit [P.IsReduced] in
theorem exp_adjoint {X : Mat b K} (hX : X ∈ adjoint b K) (hn : IsNilpotent X)
    (hA : A ∈ adjoint b K) : exp X * A * exp (-X) ∈ adjoint b K :=
  exp_conjugate_mem (adjoint b K).toSubmodule hn
    (fun _ hY => (adjoint b K).lie_mem hX hY) hA

private theorem generator_adjoint
    (hg : ∃ (i : b.support) (a : K), g = positive i a ∨ g = negative i a)
    (hA : A ∈ adjoint b K) :
    matrix g * A * matrix (g⁻¹) ∈ adjoint b K ∧
    matrix (g⁻¹) * A * matrix g ∈ adjoint b K := by
  obtain ⟨X,hX,hn,he⟩ : ∃ X ∈ adjoint b K, IsNilpotent X ∧ matrix g = exp X := by
    obtain ⟨i,a,rfl|rfl⟩ := hg
    · exact ⟨_,(adjoint b K).smul_mem a (E_mem K i),
        ⟨4,by rw [smul_pow,E_pow_four,smul_zero]⟩,positive_matrix_exp i a⟩
    exact ⟨_,(adjoint b K).smul_mem a (F_mem K i),
      ⟨4,by rw [smul_pow,F_pow_four,smul_zero]⟩,negative_matrix_exp i a⟩
  have hi : matrix (g⁻¹) = exp (-X) := by
    rw [← mul_one (matrix (g⁻¹)),← exp_mul_exp_neg_self hn,
      ← mul_assoc,← he,← matrix_mul,inv_mul_cancel,matrix_one,one_mul]
  rw [he,hi]
  refine ⟨exp_adjoint hX hn hA,?_⟩
  simpa only [neg_neg] using exp_adjoint ((adjoint b K).neg_mem hX) hn.neg hA

theorem group_adjoint (hg : g ∈ group b K) (hA : A ∈ adjoint b K) :
    matrix g * A * matrix (g⁻¹) ∈ adjoint b K := by
  refine Subgroup.closure_induction_left
    (p := fun x _ => matrix x * A * matrix (x⁻¹) ∈ adjoint b K) ?_ ?_ ?_ hg
  · simpa only [inv_one,matrix_one,one_mul,mul_one] using hA
  · intro x hx y _ hy
    simpa only [mul_inv_rev,matrix_mul,mul_assoc] using (generator_adjoint hx hy).1
  intro x hx y _ hy
  simpa only [mul_inv_rev,inv_inv,matrix_mul,mul_assoc] using (generator_adjoint hx hy).2

theorem group_adjoint_iff (hg : g ∈ group b K) :
    matrix g * A * matrix (g⁻¹) ∈ adjoint b K ↔ A ∈ adjoint b K := by
  refine ⟨fun h => ?_,group_adjoint hg⟩
  have he := group_adjoint ((group b K).inv_mem hg) h
  rwa [inv_inv,← mul_assoc,← mul_assoc,← matrix_mul,inv_mul_cancel,matrix_one,
    one_mul,mul_assoc,← matrix_mul,inv_mul_cancel,matrix_one,mul_one] at he

end GI.Geck.Bruhat
