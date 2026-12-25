module

public import GITheory.Group.Ree.Action.Basic

@[expose] public section

/-!
# The twisted exterior-square equations

The first two rows of a small Ree matrix satisfy fourteen equations.
The first seven are linear constraints on the minors. The remaining
seven recover the inverse twist of the first row. The equations will
only be used for rows arising from the generators. No characterization
of the full algebraic group is required.
-/

namespace GI.Ree

open Matrix

variable {F : Type*} [Field F]

abbrev Row (F : Type*) := Fin 7 → F

def minor (x y : Row F) (i j : Fin 7) : F := x i * y j - x j * y i

structure Frame (π : F ≃+* F) (x y : Row F) : Prop where
  q0 : minor x y 0 3 = minor x y 1 2
  q1 : minor x y 0 4 = -minor x y 1 3
  q2 : minor x y 0 5 = minor x y 2 3
  q3 : minor x y 0 6 = minor x y 1 5 + minor x y 2 4
  q4 : minor x y 1 6 = minor x y 3 4
  q5 : minor x y 2 6 = -minor x y 3 5
  q6 : minor x y 3 6 = minor x y 4 5
  p0 : minor x y 0 1 = π.symm (x 0)
  p1 : minor x y 0 2 = π.symm (x 1)
  p2 : minor x y 1 4 = -π.symm (x 2)
  p3 : minor x y 1 5 = minor x y 2 4 - π.symm (x 3)
  p4 : minor x y 2 5 = -π.symm (x 4)
  p5 : minor x y 4 6 = π.symm (x 5)
  p6 : minor x y 5 6 = π.symm (x 6)

variable {π : F ≃+* F}

theorem Twist.symm_apply (hπ : Twist π) (t : F) : π.symm t = π t ^ 3 := by
  apply π.injective
  rw [RingEquiv.apply_symm_apply,hπ.cube]

theorem Frame.identity (π : F ≃+* F) :
    Frame π ((1 : Mat F) 0) ((1 : Mat F) 1) := by
  constructor <;> simp [minor]

theorem Frame.first {x y : Row F} (h : Frame π x y)
    (hx : x 0 = 1) (h1 : x 1 = 0) (h2 : x 2 = 0) (h3 : x 3 = 0) (hy : y 0 = 0) :
    x = (1 : Mat F) 0 ∧ y = (1 : Mat F) 1 := by
  have y1 : y 1 = 1 := by simpa [minor,hx,hy] using h.p0
  have y2 : y 2 = 0 := by simpa [minor,hx,hy,h1] using h.p1
  have y3 : y 3 = 0 := by simpa [minor,hx,hy,h1,h2] using h.q0
  have y4 : y 4 = 0 := by simpa [minor,hx,hy,h1,h3] using h.q1
  have y5 : y 5 = 0 := by simpa [minor,hx,hy,h2,h3] using h.q2
  have x4 : x 4 = 0 := by simpa [minor,h1,h2,y1] using h.p2
  have x5 : x 5 = 0 := by simpa [minor,h1,h2,h3,y1,y2] using h.p3
  have y6 : y 6 = 0 := by simpa [minor,hx,h1,h2,x4,x5,hy] using h.q3
  have x6 : x 6 = 0 := by simpa [minor,y5,y6] using h.p6.symm
  constructor <;> ext i <;> fin_cases i <;>
    simp [Matrix.one_apply,hx,h1,h2,h3,x4,x5,x6,hy,y1,y2,y3,y4,y5,y6]

end GI.Ree
