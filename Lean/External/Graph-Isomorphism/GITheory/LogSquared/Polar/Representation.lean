module

public import GITheory.LogSquared.Polar.Isometry
public import GITheory.LogSquared.Polar.Alternating
public import GITheory.LogSquared.Polar.Orbit
public import GITheory.Group.Classification.Bridge.Classical.Orthogonal

@[expose] public section

/-!
# The natural action supplied by an enumerated matrix group

Only the action on columns is evaluated. The splitting and the form
are propositions used to justify the search on the original columns.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix Module GI.Simple.ClassicalBridge
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] (K : Subgroup (GL I F))

def act (g : K) : (I → F) ≃ₗ[F] (I → F) where
  toFun v := g.val.val *ᵥ v
  invFun v := (g.val⁻¹).val *ᵥ v
  left_inv v := (columns g.val).left_inv v
  right_inv v := (columns g.val).right_inv v
  map_add' _ _ := mulVec_add _ _ _
  map_smul' _ _ := mulVec_smul _ _ _

def natural : K →* (I → F) ≃ₗ[F] (I → F) :=
  MonoidHom.mk' (act K) (fun g h => map_mul columns g.val h.val)

theorem natural_injective : Function.Injective (natural K) :=
  fun _ _ h => Subtype.ext (columns.injective h)

def Split : Prop :=
  ∃ (l : ℕ) (Z : Type) (_ : AddCommGroup Z) (_ : Module F Z)
    (e : Whole F Z l ≃ₗ[F] (I → F)) (C : Chart F K Z l),
    2*l ≤ Nat.card I ∧ Nat.card I ≤ 2*l+2 ∧
    ∀ g v, e.symm (natural K g v) = C.rep g (e.symm v)

structure Model : Prop where
  form : Nonempty (Pairing (natural K))
  split : Split K

variable {K} {Z : Type} [AddCommGroup Z] [Module F Z] {l : ℕ}
    (e : Whole F Z l ≃ₗ[F] (I → F))

noncomputable def convertMatrix : Ambient F Z l ≃* GL I F :=
  (GI.Orthogonal.transport e).trans columns.symm

theorem convert_apply (g : Ambient F Z l) (x : Whole F Z l) :
    (convertMatrix e g).val *ᵥ e x = e (g x) := by
  rw [← columns_apply,convertMatrix,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  change e (g (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem realize (hl : 2*l ≤ Nat.card I) (hu : Nat.card I ≤ 2*l+2)
    (σ : F ≃+* F) (δ : F) (hs : Function.Involutive σ)
    (h : (standard σ δ Z l hs).Inside (K.comap (convertMatrix e).toMonoidHom)) :
    Split K := by
  let f := (convertMatrix e).symm.toMonoidHom.comp K.subtype
  have hf : Function.Injective f :=
    (convertMatrix e).symm.injective.comp (Subgroup.subtype_injective K)
  have he : K.comap (convertMatrix e).toMonoidHom ≤ f.range := by
    intro g hg
    exact ⟨⟨convertMatrix e g,hg⟩,(convertMatrix e).symm_apply_apply g⟩
  obtain ⟨C,hC⟩ := Chart.lift f hf (h.enlarge he)
  refine ⟨l,Z,inferInstance,inferInstance,e,C,hl,hu,?_⟩
  intro g v
  rw [hC]
  apply e.injective
  rw [e.apply_symm_apply]
  change g.val.val *ᵥ v = e (f g (e.symm v))
  rw [← convert_apply,e.apply_symm_apply,show convertMatrix e (f g) = g.val from
    (convertMatrix e).apply_symm_apply _]

end GI.LogSquared.Polar
