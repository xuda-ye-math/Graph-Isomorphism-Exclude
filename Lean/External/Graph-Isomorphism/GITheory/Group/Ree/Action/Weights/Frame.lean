module

public import GITheory.Group.Ree.Action.Frame.Basic
public import GITheory.Group.Ree.Action.Weights.Weyl

@[expose] public section

/-!
# The exterior-square equations under the torus and reversal

A diagonal matrix scales each two-column minor by the product of the
corresponding weights. Signed reversal interchanges the two columns
of each reflected minor.
-/

namespace GI.Ree

open Matrix

variable {F : Type*} [Field F] {π : F ≃+* F} {x y : Row F}

theorem minor_mul_D (π : F ≃+* F) (x y : Row F) (t : Fˣ) (i j : Fin 7) :
    minor (x ᵥ* D π t) (y ᵥ* D π t) i j =
      minor x y i j * (weights π t i * weights π t j) := by
  simp only [minor,D,vecMul_diagonal]
  ring

theorem Frame.mul_D (h : Frame π x y) (hπ : Twist π) (t : Fˣ) :
    Frame π (x ᵥ* D π t) (y ᵥ* D π t) := by
  constructor <;>
    simp only [minor_mul_D,h.q0,h.q1,h.q2,h.q3,h.q4,h.q5,h.q6,
      h.p0,h.p1,h.p2,h.p3,h.p4,h.p5,h.p6]
  all_goals simp [D,vecMul_diagonal,weights,hπ.symm_apply t.val]
  all_goals field_simp
  all_goals simp

theorem minor_mul_reversal (x y : Row F) (i j : Fin 7) :
    minor (x ᵥ* (reversal F).val) (y ᵥ* (reversal F).val) i j =
      -minor x y j.rev i.rev := by
  simp only [minor,vecMul_reversal]
  ring

theorem Frame.mul_reversal (h : Frame π x y) :
    Frame π (x ᵥ* (reversal F).val) (y ᵥ* (reversal F).val) := by
  constructor <;>
    simp [minor_mul_reversal,vecMul_reversal,Fin.rev,h.q0,h.q1,h.q2,h.q3,h.q4,h.q5,h.q6,
      h.p0,h.p1,h.p2,h.p3,h.p4,h.p5,h.p6]
  all_goals ring

end GI.Ree
