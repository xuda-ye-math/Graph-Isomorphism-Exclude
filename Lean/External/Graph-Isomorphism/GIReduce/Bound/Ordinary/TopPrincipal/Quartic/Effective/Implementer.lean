module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.ProfileMap

@[expose] public section

/-!
# Recovering a lift inside a specified matrix subalgebra

It is enough to solve a homogeneous system on its spanning list.
No choice of matrix units in the subalgebra is required. Every nonzero
solution represents the required projective lift on the whole space.
-/

namespace GI.Vector.Coordinates.ChiefSection.Action

open Module GI.FiniteAlgebra GI.ChiefStep

variable {F G U X : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    [AddCommGroup X] [Module F X] {L H : Subgroup G} [L.Normal] [H.Normal]
    {ρ : LinearRight F G U} {f : End F X →ₐ[F] End F U}
    (A : Action ρ L H f) (hf : Function.Injective f)

/-- Use the operator convention. In row-vector notation the two
products in this equality are reversed. -/
def Intertwines (ρ : LinearRight F G U) (g : G) (b : List (End F U)) (T : End F U) : Prop :=
  T ∈ rowSpan F b ∧ ∀ v ∈ b, T * v = ρ.onEnd.act g v * T

variable (g : G) (b : List (End F U)) (hb : rowSpan F b = f.range.toSubmodule)

include hb in
theorem intertwines_iff (T : End F U) :
    Intertwines ρ g b T ↔ T ∈ f.range ∧ ∀ a, T * f a = ρ.onEnd.act g (f a) * T := by
  unfold Intertwines
  rw [hb]
  refine and_congr_right fun _ => ⟨fun h a => ?_,fun h v hv => ?_⟩
  · have m : f a ∈ rowSpan F b := hb.symm ▸ show f a ∈ f.range.toSubmodule from ⟨a,rfl⟩
    generalize f a = q at m ⊢
    induction m using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => rw [mul_zero,map_zero,zero_mul]
    | add x y _ _ hx hy => rw [mul_add,map_add,add_mul,hx,hy]
    | smul c x _ hx => rw [mul_smul_comm,map_smul,smul_mul_assoc,hx]
  · have hv' : v ∈ rowSpan F b := row_mem hv
    rw [hb] at hv'
    obtain ⟨a,rfl⟩ := hv'
    exact h a

include A hf hb in
theorem solution (T : End F U) (hn : T ≠ 0) (ht : Intertwines ρ g b T) :
    ∃ c : Fˣ, T = (c : F) • f (A.σ.act g).toLinearMap := by
  obtain ⟨⟨t,rfl⟩,eq⟩ := (intertwines_iff g b hb T).mp ht
  change ∀ a, f t * f a = ρ.onEnd.act g (f a) * f t at eq
  have nt : t ≠ 0 := fun e => hn (by rw [e,map_zero])
  obtain ⟨w,hw⟩ : ∃ w, t w ≠ 0 := not_forall.mp fun h => nt (LinearMap.ext h)
  have hw' : w ≠ 0 := fun e => hw (by rw [e,map_zero])
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one F hw'
  let c := d ((A.σ.act g).symm (t w))
  have h : t = c • (A.σ.act g).toLinearMap := by
    ext x
    have he := eq (d.smulRight x)
    rw [← A.implements,← map_mul,← map_mul] at he
    have he' := LinearMap.congr_fun (hf he) w
    change t (d w • x) = A.σ.act g (c • x) at he'
    rw [hd,one_smul,map_smul] at he'
    exact he'
  have nc : c ≠ 0 := fun hz => nt (by rw [h,hz,zero_smul])
  exact ⟨Units.mk0 c nc,(congrArg f h).trans (map_smul f c _)⟩

include A hf hb in
theorem projected_solution (u : H) (T : End F U) (hn : T ≠ 0) (ht : Intertwines ρ u.val b T) :
    ∃ c : Fˣ, T = (c : F) • f (Isotropic.lift A.τ (project L H u)) := by
  obtain ⟨c,hc⟩ := A.solution hf u.val b hb T hn ht
  obtain ⟨k,hk⟩ := A.agrees u
  have he : Isotropic.lift A.τ (project L H u) = (k : F) • (A.σ.act u.val).toLinearMap :=
    LinearMap.ext hk
  refine ⟨c*k⁻¹,?_⟩
  rw [hc,he,map_smul,smul_smul,← Units.val_mul,mul_assoc,inv_mul_cancel,mul_one]

variable [Nontrivial X]

include A hf hb in
theorem has_solution :
    ∃ T : End F U, T ≠ 0 ∧ Intertwines ρ g b T := by
  let t := (A.σ.act g).toLinearMap
  refine ⟨f t,?_,(intertwines_iff g b hb _).mpr ⟨⟨t,rfl⟩,?_⟩⟩
  · intro e
    have h : t = 0 := hf (e.trans (map_zero f).symm)
    obtain ⟨x,hx⟩ := exists_ne (0 : X)
    exact hx ((A.σ.act g).injective ((LinearMap.congr_fun h x).trans (map_zero _).symm))
  · intro a
    rw [← A.implements,← map_mul,← map_mul]
    apply congrArg f
    ext x
    change A.σ.act g (a x) = A.σ.act g (a ((A.σ.act g).symm (A.σ.act g x)))
    rw [LinearEquiv.symm_apply_apply]

end GI.Vector.Coordinates.ChiefSection.Action
