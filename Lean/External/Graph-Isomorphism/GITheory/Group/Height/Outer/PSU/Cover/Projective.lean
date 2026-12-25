module

public import GITheory.Group.Height.Outer.PSU.Basic

@[expose] public section

/-!
# The standard matrix quotient in hyperbolic coordinates

Move the two outer coordinates together and apply the Hermitian change
of basis on this pair. Conjugation preserves the determinant, so the
isometry comparison restricts to special unitary groups. The resulting
map to a projective group has kernel exactly the center.
-/

namespace GI.Height.OuterBudget.Unitary

open Matrix ClassicalGroup

variable {F ι I : Type*} [Field F] [StarRing F] [Fintype ι] [Fintype I]

/-- Isolate the hyperbolic plane before changing its basis. -/
noncomputable def gather (ι F : Type*) [Field F] :
    V ι F ≃ₗ[F] Space Unit F (ι → F) :=
  let s := (LinearEquiv.funUnique Unit F F).symm
  s.prodCongr ((LinearEquiv.prodComm F (ι → F) F).trans
    (s.prodCongr (LinearEquiv.refl F (ι → F))))

theorem gather_form (v w : V ι F) :
    hermitian starRingAut (pairing starRingAut) (gather ι F v) (gather ι F w) = form v w := by
  simp only [hermitian,pairing,dotProduct,Fintype.sum_unique,Function.comp_apply,
    starRingAut_apply,star_mul,star_star]
  rfl

theorem exists_coordinates [Finite F] {z : F} (hz : star z ≠ z) (w : I ≃ Unit ⊕ Unit ⊕ ι) :
    ∃ e : V ι F ≃ₗ[F] (I → F), ∀ v v', pairing starRingAut (e v) (e v') = form v v' := by
  obtain ⟨α,ha⟩ := Hermitian.norm_neg_one hz
  obtain ⟨β,hb⟩ := Hermitian.trace_one hz
  refine ⟨(gather ι F).trans (Hermitian.coordinates ha β w), fun v v' => ?_⟩
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,Hermitian.standard ha hb w,gather_form]

variable [DecidableEq I]

omit [StarRing F] [Fintype ι] in
theorem matrix_det (e : V ι F ≃ₗ[F] (I → F)) (g : V ι F ≃ₗ[F] V ι F) :
    Matrix.det (Hermitian.matrix e g) = (LinearEquiv.det g : F) := by
  change Matrix.det (LinearMap.toMatrix' (e.conj g.toLinearMap)) = _
  rw [LinearMap.det_toMatrix',LinearEquiv.coe_det]
  exact LinearMap.det_conj g.toLinearMap e

theorem SU_eq_special (e : V ι F ≃ₗ[F] (I → F))
    (he : ∀ v w, pairing starRingAut (e v) (e w) = form v w) :
    SU ι F = Hermitian.special e := by
  have hi : Hermitian.isometryGroup e = ClassicalGroup.isometries form :=
    congrArg ClassicalGroup.isometries (funext fun v => funext (he v))
  ext g
  rw [mem_SU,Hermitian.mem_special,mem_specialUnitaryGroup_iff,
    ← Hermitian.mem_isometry,hi,matrix_det]
  exact and_congr Iff.rfl Units.val_inj.symm

/-- The comparison is by the action on columns in the new coordinates. -/
noncomputable def chartEquiv (e : V ι F ≃ₗ[F] (I → F))
    (he : ∀ v w, pairing starRingAut (e v) (e w) = form v w) :
    SU ι F ≃* specialUnitaryGroup I F :=
  (MulEquiv.subgroupCongr (SU_eq_special e he)).trans (Hermitian.matrixEquiv e)

theorem chartEquiv_apply (e : V ι F ≃ₗ[F] (I → F))
    (he : ∀ v w, pairing starRingAut (e v) (e w) = form v w)
    (g : SU ι F) (v : V ι F) : (chartEquiv e he g).val *ᵥ e v = e (g.val v) :=
  Hermitian.matrix_apply e g.val v

variable [Finite F] {z : F} {n : ℕ} {T : Type*} [Group T]

theorem exists_chartEquiv (hz : star z ≠ z) (n : ℕ) :
    Nonempty (SU (Fin (n+1)) F ≃* specialUnitaryGroup (Fin (n+3)) F) := by
  let w : Fin (n+3) ≃ Unit ⊕ Unit ⊕ Fin (n+1) := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨e,he⟩ := exists_coordinates hz w
  exact ⟨chartEquiv e he⟩

theorem cover_exact (hz : star z ≠ z)
    (e : (specialUnitaryGroup (Fin (n+3)) F ⧸ Subgroup.center _) ≃* T) :
    ∃ q : SU (Fin (n+1)) F →* T, Function.Surjective q ∧
      q.ker = Subgroup.center (SU (Fin (n+1)) F) := by
  obtain ⟨a⟩ := exists_chartEquiv hz n
  let t := (QuotientGroup.congr _ _ a (Subgroup.map_center_eq a)).trans e
  let p := QuotientGroup.mk' (Subgroup.center (SU (Fin (n+1)) F))
  refine ⟨t.toMonoidHom.comp p,t.surjective.comp (QuotientGroup.mk'_surjective _),?_⟩
  ext g
  change t (p g) = 1 ↔ _
  rw [← map_one t,t.injective.eq_iff]
  exact QuotientGroup.eq_one_iff g

theorem cover (hz : star z ≠ z)
    (e : (specialUnitaryGroup (Fin (n+3)) F ⧸ Subgroup.center _) ≃* T) :
    ∃ q : SU (Fin (n+1)) F →* T, Function.Surjective q ∧
      q.ker ≤ Subgroup.center (SU (Fin (n+1)) F) := by
  obtain ⟨q,hq,hk⟩ := cover_exact hz e
  exact ⟨q,hq,hk.le⟩

end GI.Height.OuterBudget.Unitary
