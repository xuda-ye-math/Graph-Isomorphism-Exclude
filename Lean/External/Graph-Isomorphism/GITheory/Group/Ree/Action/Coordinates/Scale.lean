module

public import GITheory.Group.Ree.Action.Coordinates.Matrix
public import GITheory.Group.Ree.Action.Weights.Scale

@[expose] public section

/-!
# Diagonal action on all three Ree coordinates
-/

namespace GI.Ree

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F}

theorem scale_shift (hπ : Twist π) (t : Fˣ) (x y z : F) :
    diagonal π t * shift π x y z =
      shift π (scalar π t * x) (scalarBeta π t * y) (t.val * z) * diagonal π t := by
  apply Subtype.ext
  apply Units.ext
  change D π t * (shift π x y z).val.val = (shift π _ _ _).val.val * D π t
  rw [shift_val,shift_val,← mul_assoc,← mul_assoc,scale_alpha hπ,
    mul_assoc _ (D π t) (beta π y),scale_beta hπ]
  simp only [mul_assoc,scale π]

end GI.Ree
