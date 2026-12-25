module

public import GITheory.Group.Ree.Action.Frame.Basic

@[expose] public section

/-!
# The exterior-square equations under the alpha generator

Each identity is a linear combination of the input equations.
Terms with coefficient three vanish in the defining characteristic.
-/

namespace GI.Ree

open Matrix

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F} {x y : Row F}

set_option maxHeartbeats 2600000 in
theorem Frame.mul_alpha (h : Frame π x y) (hπ : Twist π) (t : F) :
    Frame π (x ᵥ* alpha π t) (y ᵥ* alpha π t) := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have q0 := h.q0
  have q1 := h.q1
  have q2 := h.q2
  have q3 := h.q3
  have q4 := h.q4
  have q5 := h.q5
  have q6 := h.q6
  have p0 := h.p0
  have p1 := h.p1
  have p2 := h.p2
  have p3 := h.p3
  have p4 := h.p4
  have p5 := h.p5
  have p6 := h.p6
  unfold minor at q0 q1 q2 q3 q4 q5 q6 p0 p1 p2 p3 p4 p5 p6
  constructor <;>
    simp [minor,vecMul, dotProduct, Fin.sum_univ_seven,alpha, hπ.symm_apply t]
  · linear_combination q0
  · linear_combination 2 * (π t) * q0 + q1
      + ((π t) * (x 1 * y 2 - x 2 * y 1)) * h3
  · linear_combination -t * q1 + q2
  · linear_combination 2 * t * (π t) * q1 - 2 * (π t) * q2
      + q3 - 3 * t ^ 2 * (π t) ^ 3 * p0
      + (-t * (π t) * (x 1 * y 3 - x 3 * y 1) - (π t) * (x 2 * y 3 - x 3 * y 2)
      - t ^ 2 * (π t) ^ 3 * π.symm (x 0)) * h3
  · linear_combination -t * (π t) ^ 3 * q0 + t * (π t) ^ 2 * q1
      - (π t) ^ 2 * q2 + (π t) * q3
      + q4 - 3 * t ^ 2 * (π t) ^ 4 * p0
      + (-t * (π t) ^ 2 * (x 1 * y 3 - x 3 * y 1) - (π t) ^ 2 * (x 2 * y 3 - x 3 * y 2)
      - t ^ 2 * (π t) ^ 4 * π.symm (x 0)) * h3
  · linear_combination t ^ 2 * (π t) ^ 3 * q0 + t * q4
      + q5
      + (t ^ 2 * (π t) ^ 3 * (x 1 * y 2 - x 2 * y 1)) * h3
  · linear_combination -2 * t ^ 2 * (π t) ^ 4 * q0 - 2 * t ^ 2 * (π t) ^ 3 * q1
      + t * (π t) ^ 3 * q2 + t * (π t) * q4
      + (π t) * q5 + q6
      + (t ^ 2 * (π t) ^ 3 * (x 1 * y 3 - x 3 * y 1) + t * (π t) * (x 3 * y 4 - x 4 * y 3)
      - (π t) * (x 3 * y 5 - x 5 * y 3)) * h3
  · linear_combination p0
  · linear_combination t * p0 + p1
  · linear_combination (π t) ^ 2 * q0 + (π t) * q1
      - (π t) ^ 3 * p1 + p2
  · linear_combination -t * (π t) * q1 + (π t) * q2
      - t * (π t) ^ 3 * p1 - 2 * t * p2
      + p3
      + (t * π.symm (x 2)) * h3
  · linear_combination t ^ 3 * (π t) ^ 3 * p0 + t ^ 2 * (π t) ^ 3 * p1
      - t ^ 2 * p2 + t * p3
      + p4
  · linear_combination -t ^ 2 * (π t) ^ 5 * q0 - 2 * t ^ 2 * (π t) ^ 4 * q1
      + t * (π t) ^ 4 * q2 - t * (π t) ^ 3 * q3
      - t * (π t) ^ 2 * q4 - (π t) ^ 2 * q5
      + (π t) * q6 + 2 * t ^ 3 * (π t) ^ 6 * p0
      + (π t) ^ 3 * p4 + p5
      + (-t ^ 2 * (π t) ^ 5 * (x 1 * y 2 - x 2 * y 1) + t ^ 2 * (π t) ^ 4 * (x 1 * y 3 - x 3 * y 1)
      - t * (π t) ^ 3 * (x 2 * y 4 - x 4 * y 2) + t ^ 3 * (π t) ^ 6 * π.symm (x 0)) * h3
  · linear_combination -t ^ 2 * (π t) ^ 3 * q3 + t ^ 4 * (π t) ^ 6 * p0
      - t ^ 3 * (π t) ^ 6 * p1 - t ^ 3 * (π t) ^ 3 * p2
      - t * (π t) ^ 3 * p4 - t * p5
      + p6

end GI.Ree
