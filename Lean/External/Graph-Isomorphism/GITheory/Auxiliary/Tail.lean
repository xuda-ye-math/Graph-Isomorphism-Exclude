module

public import GITheory.Position.Batches.Alignment

@[expose] public section

/-!
# A single subspace problem on a restricted projective representation

Move the target back by the inverse of the chosen tail. The scalar
defect in a projective product is absorbed by a coefficient unit.
The tail does not have to lie in the restricted subgroup.
-/

namespace GI.Position.Batches.Context

open GI.FiniteAlgebra

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C)

def pull {S : Type*} [Group S] (p : S →* H) : Context F S V C where
  action := D.action.comap p
  one x := by change D.action.act (p 1) x = x; rw [map_one,D.one]
  commutes g x c := D.commutes (p g) x c

def back (z : H) (W : Submodule F V) := W.map (D.action.act z).symm.toLinearMap

theorem tail_iff (U W : Submodule F V) (g z : H) :
    D.aligns U W (g*z) ↔ D.aligns U (D.back z W) g := by
  have h : (D.back z W).map (D.move z 1).toLinearMap = W := by
    rw [D.move_basic]
    exact carry_inv (e := (D.action.act z).symm) rfl
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,hv⟩ := D.move_inv z 1
    obtain ⟨a,ha⟩ := D.move_mul (g*z) z⁻¹ u v
    rw [mul_inv_cancel_right,← hv] at ha
    exact ⟨a,by rw [← ha]; exact carry_mul hu (carry_inv h)⟩
  · rintro ⟨u,hu⟩
    obtain ⟨v,hv⟩ := D.move_mul g z u 1
    exact ⟨v,by rw [← hv]; exact carry_mul hu h⟩

end GI.Position.Batches.Context
