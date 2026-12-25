module

public import GITheory.Group.Ree.Action.Coordinates.Matrix

@[expose] public section

/-!
# The small Ree multiplication law

Multiplying the two triangular matrices gives a triangular law on
triples. Cubing after applying the twist recovers its inverse.
-/

namespace GI.Ree

open Matrix

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F}

set_option maxHeartbeats 1200000 in
theorem shift_mul (hπ : Twist π) (x y z a b c : F) :
    shift π x y z * shift π a b c =
      shift π (x + a) (y + b - x * (π a)^3)
        (z + c - x^2 * (π a)^3 + x * a * (π a)^3 - a * y) := by
  apply Subtype.ext
  apply Units.ext
  change (shift π x y z).val.val * (shift π a b c).val.val =
    (shift π _ _ _).val.val
  rw [shift_matrix,shift_matrix,shift_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_seven,map_sub,map_pow,hπ a] <;> grind only

end GI.Ree
