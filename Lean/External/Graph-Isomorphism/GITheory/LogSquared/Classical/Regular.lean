module

public import GITheory.LogSquared.Classical.MatrixSpan

@[expose] public section

/-!
# A nonzero module for the prescribed multiplier

Translate a function on the index group, twisting its value at the
source by the same factor as in the product of two basis elements.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Multiplicative

variable {U Z K : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K] (D : Data U Z K)

theorem phase_left (z w u : U) :
    D.phase (z+w) u = D.phase z u * D.phase w u := by
  unfold phase
  rw [map_add D.c,AddMonoidHom.add_apply,ofAdd_add,map_mul,Units.val_mul]

theorem phase_right (z w u : U) :
    D.phase z (w+u) = D.phase z w * D.phase z u := by
  unfold phase
  rw [map_add (D.c z),ofAdd_add,map_mul,Units.val_mul]

theorem phase_ne (z w : U) : D.phase z w ≠ 0 := Units.ne_zero _

def regular (z : U) : (U → K) ≃ₗ[K] (U → K) where
  toFun f x := D.phase z (x-z) * f (x-z)
  invFun f x := (D.phase z x)⁻¹ * f (x+z)
  left_inv f := by
    funext x
    simp only [add_sub_cancel_right,inv_mul_cancel_left₀ (D.phase_ne _ _)]
  right_inv f := by
    funext x
    simp only [sub_add_cancel,mul_inv_cancel_left₀ (D.phase_ne _ _)]
  map_add' f g := by
    funext x
    exact mul_add _ _ _
  map_smul' a f := by
    funext x
    exact mul_left_comm _ a _

theorem regular_acts : D.Acts D.regular := by
  intro z w f
  funext x
  obtain ⟨u,rfl⟩ := (Equiv.addRight (z+w)).surjective x
  change D.phase z (u+(z+w)-z) * (D.phase w (u+(z+w)-z-w) * f (u+(z+w)-z-w)) =
    D.phase z w * (D.phase (z+w) (u+(z+w)-(z+w)) * f (u+(z+w)-(z+w)))
  rw [show u+(z+w)-z = w+u by abel,add_sub_cancel_left,add_sub_cancel_right,
    phase_left,phase_right]
  ac_rfl

end GI.LogSquared.Classical.Twist.Data
