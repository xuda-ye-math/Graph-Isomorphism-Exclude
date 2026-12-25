module

public import GITheory.Group.Height.Outer.PSp.Geometry.Scaled
public import GITheory.Group.Height.Outer.PSp.Recognize.Form
public import Mathlib.LinearAlgebra.Center

@[expose] public section

/-!
# Central elements of the symplectic cover

A central element commutes with every transvection. Evaluating on
a vector dual to the direction shows that every line is invariant.
The resulting scalar has square one by the isometry condition.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

theorem linear_scalar {f : (E × E) →ₗ[F] (E × E)}
    (h : ∀ v, v ≠ 0 → ∃ c : F, c • v = f v) :
    ∃ c : F, ∀ v, f v = c • v := by
  obtain ⟨c,hc⟩ := f.exists_eq_smul_id_of_forall_notLinearIndependent fun v => by
    by_cases hv : v = 0
    · simp [hv,linearIndependent_fin2]
    obtain ⟨a,ha⟩ := h v hv
    exact fun hi => (LinearIndependent.pair_iff' hv).mp hi a ha
  exact ⟨c,fun v => by rw [hc]; rfl⟩

theorem scalar_central (g : Sp ℓ) {c : F} (h : ∀ v, g.val v = c • v) :
    g ∈ Subgroup.center (Sp ℓ) := by
  apply Subgroup.mem_center_iff.mpr
  intro a
  apply Symplectic.ext
  intro v
  rw [Symplectic.mul_apply,Symplectic.mul_apply,h,h,map_smul]

theorem scalar_center (hℓ : ℓ 1 = 1) (g : Sp ℓ) (hg : g ∈ Subgroup.center (Sp ℓ)) :
    ∃ c : F, c^2 = 1 ∧ ∀ v, g.val v = c • v := by
  have h (v : E × E) (hv : v ≠ 0) : ∃ c : F, c • v = g.val v := by
    obtain ⟨w,hw⟩ := pair_nonzero hℓ hv
    have he := congrArg (fun a : Sp ℓ => a.val w)
      (Subgroup.mem_center_iff.mp hg (transvection ℓ v))
    rw [Symplectic.mul_apply,Symplectic.mul_apply,transvection_apply,transvection_apply,hw,one_smul,map_add] at he
    exact ⟨_,add_left_cancel he⟩
  obtain ⟨c,hc⟩ := linear_scalar (f := g.val.toLinearMap) h
  change ∀ v, g.val v = c • v at hc
  refine ⟨c,?_,hc⟩
  obtain ⟨w,hw⟩ := pair_nonzero hℓ (v := (1,0)) (by simp)
  have he := preserve g (1,0) w
  rw [hc,hc,smul_pair,pair_smul,hw,mul_one,← pow_two] at he
  exact he

end GI.Height.OuterBudget.Symp
