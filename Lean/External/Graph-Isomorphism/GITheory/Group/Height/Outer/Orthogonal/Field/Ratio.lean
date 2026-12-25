module

public import GITheory.Group.Height.Outer.Orthogonal.Basic
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.LinearAlgebra.Center

@[expose] public section

/-!
# The multiplier from an inversion identity

For an anisotropic form the inversion identity holds at every nonzero
vector. After cancellation it says a single linear endomorphism
preserves every line. Its scalar is the desired multiplier.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z}

theorem inversion_ratio [Nontrivial Z] (ha : ∀ x, R x = 0 → x = 0)
    (A : Z ≃+ Z) (σ : RingAut F) (hA : ∀ (c : F) (x : Z), A (c • x) = σ c • A x)
    (L M : Z ≃ₗ[F] Z) (h : ∀ x, R x ≠ 0 → A ((R x)⁻¹ • L x) = (R (A x))⁻¹ • M (A x)) :
    ∃ m : F, m ≠ 0 ∧ ∀ x, R (A x) = m * σ (R x) := by
  have hi (c : F) (x : Z) : A.symm (c • x) = σ.symm c • A.symm x := by
    apply A.injective
    rw [AddEquiv.apply_symm_apply,hA,AddEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
  let D : Z →ₗ[F] Z :=
    { toFun := fun y => M (A (L.symm (A.symm y)))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro c x
        change M (A (L.symm (A.symm (c • x)))) = c • M (A (L.symm (A.symm x)))
        rw [hi,map_smul L.symm,hA,RingEquiv.apply_symm_apply,map_smul M] }
  have hd (x : Z) : D (A (L x)) = M (A x) := by
    change M (A (L.symm (A.symm (A (L x))))) = _
    rw [AddEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  have hr (x : Z) (hx : x ≠ 0) :
      (R (A x) / σ (R x)) • A (L x) = D (A (L x)) := by
    have h₁ : R x ≠ 0 := mt (ha x) hx
    have h₂ : R (A x) ≠ 0 := mt (ha _) ((map_ne_zero_iff _ A.injective).mpr hx)
    have he := h x h₁
    rw [hA,map_inv₀] at he
    rw [hd,div_eq_mul_inv,mul_smul,he,smul_inv_smul₀ h₂]
  obtain ⟨m,hm⟩ := D.exists_eq_smul_id_of_forall_notLinearIndependent fun y => by
    by_cases hy : y = 0
    · simp [hy,linearIndependent_fin2]
    obtain ⟨u,rfl⟩ := A.surjective y
    obtain ⟨x,rfl⟩ := L.surjective u
    have hx : x ≠ 0 := by rintro rfl; simp at hy
    exact fun hlin => (LinearIndependent.pair_iff' hy).mp hlin _ (hr x hx)
  have hf (x : Z) : R (A x) = m * σ (R x) := by
    by_cases hx : x = 0
    · simp [hx]
    have hs := hr x hx
    rw [hm] at hs
    have hn : A (L x) ≠ 0 :=
      (map_ne_zero_iff _ A.injective).mpr ((map_ne_zero_iff _ L.injective).mpr hx)
    exact (div_eq_iff ((map_ne_zero_iff _ σ.injective).mpr (mt (ha _) hx))).mp
      (smul_left_injective F hn hs)
  refine ⟨m,?_,hf⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : Z)
  intro he
  apply (map_ne_zero_iff _ A.injective).mpr hv
  apply ha
  rw [hf,he,zero_mul]

end GI.Height.OuterBudget.Quad
