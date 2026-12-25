module

public import GIReduce.LogSquared.Coordinates.FrameCorner

@[expose] public section

/-! # Local coefficients between independently normalized source and target frames -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open Module
variable {F V W U X : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
    [AddCommGroup X] [Module F X] {n m l t : ℕ}
    (b : Basis (Fin n) F V) (c : Basis (Fin m) F W) (e : V ≃ₗ[F] W)
    (a : Basis (Fin l) F U) (w : Basis (Fin t) F X) (f : U ≃ₗ[F] X)
    (g : W ≃ₗ[F] X)

def firstWeight : Fˣ :=
  if h : 0 < n then weight b c e ⟨0,h⟩ else 1

theorem transfer (j : Fin n) (k : Fin l) (x : V) :
    (((normalized b c e j).trans g).trans (normalized a w f k).symm) x =
      ((weight b c e j / weight a w f k : Fˣ) : F) • f.symm (g (e x)) := by
  have h (y : X) : (normalized a w f k).symm y =
      ((weight a w f k)⁻¹ : Fˣ).val • f.symm y := map_smul f.symm _ _
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,h,normalized_apply,
    map_smul,map_smul,div_eq_mul_inv,Units.val_mul,mul_comm,mul_smul]

theorem first_transfer (hn : 0 < n) (hl : 0 < l) (x : V) :
    (((normalized b c e ⟨0,hn⟩).trans g).trans (normalized a w f ⟨0,hl⟩).symm) x =
      ((firstWeight b c e / firstWeight a w f : Fˣ) : F) • f.symm (g (e x)) := by
  rw [firstWeight,firstWeight,dite_eq_left hn,dite_eq_left hl,transfer]

end GI.LogSquared.Coordinates.FrameScale
end
