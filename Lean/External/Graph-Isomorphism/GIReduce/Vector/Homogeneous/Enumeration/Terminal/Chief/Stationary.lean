module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Action

@[expose] public section

/-!
# The projective action of a fixed slot

A stabilizer element acts as a scalar exactly when its induced
automorphism of the simple factor is the identity. On the chief
upper subgroup, its lift agrees projectively with the simple action.
This identifies both images using matrix comparisons on the cover.
-/

noncomputable section

namespace GI.Vector.Coordinates.Normalized

open GI.FiniteAlgebra Module

variable {F T V : Type} [Field F] [Group T] [Group.IsPerfect T]
    [AddCommGroup V] [Module F V] (τ : ProjectiveRight F T V)

theorem inner_compare (hf : Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) = ⊤)
    (L : V ≃ₗ[F] V) (u : T)
    (h : ∀ a, ∃ c : Fˣ, L.conj (τ.act a).toLinearMap =
      (c : F) • (τ.act (u⁻¹*a*u)).toLinearMap) :
    ∃ c : Fˣ, ∀ v, L v = (c : F) • τ.act u v := by
  let M := L.trans (τ.act u).symm
  have fixes : M.conj.toLinearMap = LinearMap.id := by
    apply LinearMap.ext_on_range hf
    intro t
    apply fixes_lifts τ M
    intro a
    obtain ⟨c,hc⟩ := h a
    obtain ⟨b,hb⟩ := ChiefSection.conjugate_lift τ u a
    refine ⟨c*b⁻¹,?_⟩
    apply (τ.act u).conj.injective
    have hh (A : End F V) : (τ.act u).conj (M.conj A) = L.conj A :=
      by
        ext v
        rw [LinearEquiv.conj_apply_apply,LinearEquiv.conj_apply_apply,
          LinearEquiv.conj_apply_apply]
        simp only [M,LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
          LinearEquiv.apply_symm_apply,LinearEquiv.symm_symm]
    rw [hh,hc,map_smul,hb,← mul_smul,← Units.val_mul,inv_mul_cancel_right]
  obtain ⟨c,hc⟩ := Decompose.scalar M (LinearEquiv.refl F V)
    (fun A => LinearMap.congr_fun fixes A)
  refine ⟨c,fun v => ?_⟩
  specialize hc v
  change (τ.act u).symm (L v) = (c : F) • v at hc
  rw [← map_smul,← hc,(τ.act u).apply_symm_apply]

omit [Group.IsPerfect T] in
theorem detects (hf : ∀ t, (∃ c : Fˣ, ∀ v, τ.act t v = (c : F) • v) → t = 1)
    {t u : T} (h : ∃ c : Fˣ, ∀ v, τ.act t v = (c : F) • τ.act u v) : t = u := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := τ.act_mul t u⁻¹
  obtain ⟨c,hc⟩ := τ.act_mul u u⁻¹
  rw [mul_inv_cancel] at hc
  obtain ⟨e,he⟩ := (ChiefSection.in_kernel_iff τ 1).mp τ.conjugation.left.ker.one_mem
  apply mul_inv_eq_one.mp
  refine hf _ ⟨b*(a*(c⁻¹*e)),fun v => ?_⟩
  rw [hb,ha,map_smul,Units.val_mul,Units.val_mul,Units.val_mul,
    mul_smul,mul_smul,mul_smul,← he,hc,← mul_smul ((c⁻¹ : Fˣ) : F),← Units.val_mul,inv_mul_cancel,
    Units.val_one,one_smul]

end GI.Vector.Coordinates.Normalized

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

private theorem alignFactor (g : N.G) (j : C.activeSlots)
    (hj : C.activePerm g i = j) (h : j = i)
    (L : C.movingSpace j ≃ₗ[N.powerBase.K] C.movingSpace i)
    (hL : ∀ t, ∃ c : N.powerBase.Kˣ, ∀ v,
      L ((C.movingAction j).act (C.movingAt g i j hj t) v) =
        (c : N.powerBase.K) • (C.movingAction i).act t (L v))
    (t : C.movingType i) :
    ∃ c : N.powerBase.Kˣ,
      (TensorMotion.align (V := C.movingSpace) i h L).conj
        ((C.movingAction i).act (C.movingAt g i i (hj.trans h) t)).toLinearMap =
        (c : N.powerBase.K) • ((C.movingAction i).act t).toLinearMap := by
  cases h
  obtain ⟨c,hc⟩ := hL t
  refine ⟨c,LinearMap.ext fun v => ?_⟩
  obtain ⟨w,rfl⟩ := L.surjective v
  change L.conj _ (L w) = _
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  exact hc w

variable [Nontrivial N.V]

abbrev fixedAction := C.movingSystem.slotAction i

theorem fixedFactor (g : C.slotFix i) (t : C.movingType i) :
    ∃ c : N.powerBase.Kˣ, ((C.fixedAction i).act g).conj ((C.movingAction i).act t).toLinearMap =
      (c : N.powerBase.K) • ((C.movingAction i).act (C.movingAut i g⁻¹ t)).toLinearMap := by
  have h := C.alignFactor i g.val _ rfl (C.slot_fixed i g)
    (C.movingSystem.lift g.val i) (C.movingFactor g.val i) (C.movingAut i g⁻¹ t)
  have e : C.movingAt g.val i i (C.slot_fixed i g) (C.movingAut i g⁻¹ t) = t := by
    change C.movingAut i g (C.movingAut i g⁻¹ t) = _
    rw [map_inv,MulAut.apply_inv_self]
  rw [e] at h
  exact h

theorem fixedKernel : Normalized.ScalarKernel (C.fixedAction i) (C.movingAut i) :=
  Normalized.perfect_kernel (C.movingAction i) _ _ (C.movingFull i) (C.fixedFactor i)

theorem fixedInner (g : C.activeSeries.upper i.1.val) :
    ∃ c : N.powerBase.Kˣ, ∀ v,
      (C.fixedAction i).act (C.upperFix i g) v =
        (c : N.powerBase.K) • (C.movingAction i).act (C.upperRead i g) v := by
  apply Normalized.inner_compare _ (C.movingFull i)
  intro t
  have h := C.fixedFactor i (C.upperFix i g) t
  rw [map_inv,C.movingAut_upper,← map_inv, MulAut.conj_apply, inv_inv] at h
  exact h

theorem fixed_iff (g : C.slotFix i) :
    g ∈ (ProjectiveImage.image (C.fixedAction i)).ker ↔ C.movingAut i g = 1 := by
  refine ⟨fun hg => ?_, fun h => (ChiefSection.in_kernel_iff _ _).mpr (C.fixedKernel i g h)⟩
  apply inv_injective
  rw [← map_inv,inv_one]
  apply MulEquiv.ext
  intro t
  obtain ⟨c,hc⟩ := C.fixedFactor i g t
  rw [(ChiefSection.in_kernel (C.fixedAction i) g).mp hg] at hc
  exact (Normalized.detects _ (C.movingFaithful i) ⟨c,LinearMap.congr_fun hc⟩).symm

end GI.Vector.Affine.Frame.Chief

end
