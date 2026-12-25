module

public import GIReduce.LogSquared.Coordinates.FrameSource
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Transport

@[expose] public section

/-! # Recover a slot operator from the projective action of its transporter -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose Module PiTensorProduct
open scoped TensorProduct

variable {F I G : Type} [Field F] [Group G] [DecidableEq I]
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (M : TensorMotion F V G) (g : G)

theorem backwards (x y : I) (h : M.π g x = y) (A : End F (V x)) :
    (M.operator g).symm.conj (slot F V x A) =
      slot F V y ((M.identify g x y h).conj A) := by
  subst y
  let e := M.lift g x
  have he : e.conj (e.symm.conj A) = A := by
    ext v
    simp only [LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]
  have hu : (M.operator g).conj (slot F V (M.π g x) (e.symm.conj A)) = slot F V x A :=
    (slot_conj M g x (e.symm.conj A)).trans (congrArg (slot F V x) he)
  change _ = slot F V (M.π g x) (e.symm.conj A)
  apply LinearMap.ext
  intro v
  apply (M.operator g).injective
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply,LinearEquiv.symm_symm]
  have h := LinearMap.congr_fun hu (M.operator g v)
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] at h
  exact h.symm

theorem scaled_conj {U : Type} [AddCommGroup U] [Module F U] (T R : U ≃ₗ[F] U)
    (c : Fˣ) (h : ∀ v, T v = (c : F) • R v) (A : End F U) :
    T.symm.conj A = R.symm.conj A := by
  ext v
  apply T.injective
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm,LinearEquiv.symm_symm,h,h,map_smul,LinearEquiv.apply_symm_apply]

theorem by_action (x y : I) (h : M.π g x = y) (A : End F (V x))
    (T : (⨂[F] i, V i) ≃ₗ[F] (⨂[F] i, V i))
    (ht : ∃ c : Fˣ, ∀ v, T v = (c : F) • M.operator g v) :
    T.symm.conj (slot F V x A) =
      slot F V y ((M.identify g x y h).conj A) := by
  obtain ⟨c,hc⟩ := ht
  rw [scaled_conj T (M.operator g) c hc, backwards M g x y h A]

end GI.LogSquared.Coordinates.FrameScale
end
