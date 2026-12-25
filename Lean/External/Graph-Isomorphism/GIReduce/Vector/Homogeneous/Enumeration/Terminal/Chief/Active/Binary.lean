module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Recognition
public import GITheory.Bound.Enumeration.Scale

@[expose] public section

/-!
# Unary bound on the binary subset search
-/

namespace GI.Vector.Affine.Frame.Chief

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (main : GI.CFSG.Factors) (a : C.activeSlots)

theorem binary_le_work (h : C.needsLetters a) :
    2 ^ C.letterCount a main h ≤ GI.Enumeration.workScale d :=
  Nat.pow_le_pow_right (by decide)
    ((C.letterSize a main h).2.trans (Nat.le_mul_of_pos_right _ (Scales.mk d).r_pos))

end GI.Vector.Affine.Frame.Chief
