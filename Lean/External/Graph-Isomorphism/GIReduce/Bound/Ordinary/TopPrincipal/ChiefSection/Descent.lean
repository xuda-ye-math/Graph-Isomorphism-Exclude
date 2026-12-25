module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Ambient

@[expose] public section

/-!
# Projective descent through a normal section

When the lower subgroup fixes all endomorphisms under conjugation,
arbitrary quotient representatives give a projective action of the
section. The projective class of a lift is independent of the choice.
-/

namespace GI.Vector.Coordinates.ChiefSection

open GI.FiniteAlgebra GI.ChiefStep Module

variable {F G X : Type} [Field F] [Group G] [AddCommGroup X] [Module F X]
    (σ : ProjectiveRight F G X)

theorem in_kernel (g : G) :
    g ∈ σ.conjugation.left.ker ↔ ∀ a, (σ.act g).conj a = a := by
  rw [MonoidHom.mem_ker,← inv_inj,← map_inv,inv_one,LinearEquiv.ext_iff]
  simp only [LinearRight.left_apply,inv_inv]
  rfl

theorem in_kernel_iff (g : G) :
    g ∈ σ.conjugation.left.ker ↔ ∃ c : Fˣ, ∀ x, σ.act g x = (c : F) • x := by
  rw [in_kernel]
  constructor
  · intro h
    exact Decompose.scalar (σ.act g) (LinearEquiv.refl F X) h
  · rintro ⟨c,hc⟩ a
    exact ProjectiveRight.conj_proportional (f := LinearEquiv.refl F X) hc a

variable {L U : Subgroup G} [L.Normal] (hl : L ≤ σ.conjugation.left.ker)

include hl

theorem proportional (u v : U) (h : project L U u = project L U v) :
    ∃ c : Fˣ, ∀ x, σ.act u.val x = (c : F) • σ.act v.val x := by
  have hu : u.val * v.val⁻¹ ∈ L := (project_kernel L U (u*v⁻¹)).mp
    (by rw [map_mul,map_inv,h,mul_inv_cancel])
  obtain ⟨a,ha⟩ := (in_kernel_iff σ _).mp (hl hu)
  obtain ⟨b,hb⟩ := σ.act_mul (u.val*v.val⁻¹) v.val
  rw [inv_mul_cancel_right] at hb
  refine ⟨b*a,fun x => ?_⟩
  rw [hb,ha,map_smul,Units.val_mul,mul_smul]

theorem descend [U.Normal] :
    ∃ τ : ProjectiveRight F (sectionGroup L U) X,
      (∀ u : U, ∃ c : Fˣ, ∀ x, τ.act (project L U u) x = (c : F) • σ.act u.val x) ∧
      ∀ g t, ∃ c : Fˣ, (σ.act g).conj (τ.act t).toLinearMap =
        (c : F) • (τ.act (conjugation L U g⁻¹ t)).toLinearMap := by
  obtain ⟨r,hr⟩ := (project_onto L U).hasRightInverse
  let τ : ProjectiveRight F (sectionGroup L U) X := {
    act t := σ.act (r t).val
    act_mul t s := by
      obtain ⟨a,ha⟩ := proportional σ hl (r (t*s)) (r t * r s)
        (by rw [map_mul,hr,hr,hr])
      obtain ⟨b,hb⟩ := σ.act_mul (r t).val (r s).val
      refine ⟨a*b,fun x => ?_⟩
      rw [ha,Subgroup.coe_mul,hb,Units.val_mul,mul_smul] }
  refine ⟨τ,fun u => proportional σ hl _ _ (hr _),?_⟩
  intro g t
  let u : U := ⟨g⁻¹*(r t).val*g,Subgroup.Normal.conj_mem' inferInstance _ (r t).property g⟩
  have hu : project L U u = conjugation L U g⁻¹ t := by
    have h := conjugation_project L U g⁻¹ (r t)
    rw [hr] at h
    refine (congrArg (project L U) (Subtype.ext ?_)).trans h.symm
    change g⁻¹*(r t).val*g = g⁻¹*(r t).val*g⁻¹⁻¹
    rw [inv_inv]
  obtain ⟨a,ha⟩ := conjugate_lift σ g (r t).val
  obtain ⟨b,hb⟩ := proportional σ hl u (r (conjugation L U g⁻¹ t)) (hu.trans (hr _).symm)
  have hh : (σ.act (g⁻¹*(r t).val*g)).toLinearMap =
      (b : F) • (τ.act (conjugation L U g⁻¹ t)).toLinearMap := LinearMap.ext hb
  refine ⟨a*b,?_⟩
  change (σ.act g).conj (σ.act (r t).val).toLinearMap = _
  rw [ha,hh,Units.val_mul,mul_smul]

end GI.Vector.Coordinates.ChiefSection
