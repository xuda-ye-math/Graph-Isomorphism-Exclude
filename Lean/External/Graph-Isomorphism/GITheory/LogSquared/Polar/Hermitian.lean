module

public import GITheory.LogSquared.Polar.Representation
public import GITheory.LogSquared.Models.MatrixMap
public import GITheory.Group.Unitary.Matrix

@[expose] public section

/-!
# Compatibility of the catalogue action with unitary coordinates
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix Module GI.Simple.ClassicalBridge GI.ClassicalGroup
open _root_.CFSG.Open
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] {l m : ℕ}

open GI.Hermitian
variable {Z : Type} [AddCommGroup Z] [Module F Z]

theorem convert_eq (e : Whole F Z l ≃ₗ[F] (I → F)) (g : Ambient F Z l) :
    (convertMatrix e g).val = matrix e g := by
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [convert_apply,matrix_apply]

variable [StarRing F] {q : ℕ} (h : ∀ x : F, star x = x^q)

include h

theorem special_le (e : Whole F Z l ≃ₗ[F] (Fin m → F)) :
    special e ≤ (StatedSU m q F).comap (convertMatrix e).toMonoidHom := by
  intro g hg
  obtain ⟨w,hw⟩ := Models.su_equiv m h
  let a : specialUnitaryGroup (Fin m) F := ⟨matrix e g,(mem_special e g).mp hg⟩
  have he : (w a).val = convertMatrix e g := Units.ext ((hw a).trans (convert_eq e g).symm)
  change convertMatrix e g ∈ StatedSU m q F
  rw [← he]
  exact (w a).property

theorem su_pair (m : ℕ) : Nonempty (Pairing (natural (StatedSU m q F))) := by
  let f (x : Fin m → F) : Dual F (Fin m → F) :=
    { toFun y := pairing starRingAut x y
      map_add' y z := right_add _ _ _ _
      map_smul' a y := dotProduct_smul _ _ _ }
  refine ⟨⟨f,?_,?_⟩⟩
  · intro x y he
    funext i
    have hh : (starRingAut ∘ x) ⬝ᵥ Pi.single i 1 = (starRingAut ∘ y) ⬝ᵥ Pi.single i 1 :=
      LinearMap.congr_fun he _
    rw [dotProduct_single,dotProduct_single,mul_one,mul_one] at hh
    exact starRingAut.injective hh
  intro g x y
  obtain ⟨w,hw⟩ := Models.su_equiv m h
  obtain ⟨a,rfl⟩ := w.surjective g
  change pairing starRingAut ((w a).val.val *ᵥ x) ((w a).val.val *ᵥ y) = _
  rw [hw]
  exact (unitary_iff _).mp a.property.1 x y

end GI.LogSquared.Polar
