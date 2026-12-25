module

public import GITheory.Group.Wilson.Long

@[expose] public section

/-!
# The short root element of order four

The image of each coordinate is obtained from the basis-vector
formulas of [Wilson, §4](https://webspace.maths.qmul.ac.uk/r.a.wilson/pubs_files/ReeF4alg.pdf#page=7).
We check both its square and its fourth power.
-/

namespace GI.Wilson

open Point
variable {F : Type*} [Field F]

def step (x : Space F) : Space F
  | bm4 => x bm4 + x am4 + x am3 + x bm3
  | am4 => x am4 + x am3
  | am3 => x am3 + x bm3
  | am2 => x am2 + x bm2 + x bp1 + x am1
  | bm2 => x bm2 + x bp1
  | bp1 => x bp1 + x am1
  | ap1 => x ap1 + x bm1 + x bp2 + x ap2
  | bm1 => x bm1 + x bp2
  | bp2 => x bp2 + x ap2
  | bp3 => x bp3 + x ap3 + x ap4 + x bp4
  | ap3 => x ap3 + x ap4
  | ap4 => x ap4 + x bp4
  | m2 => x m2 + x m1 + x p1 + x p2
  | m1 => x m1 + x az + x p1
  | z => x z + x p1 + x p2
  | p1 => x p1 + x p2
  | i => x i

def square (x : Space F) : Space F
  | bm4 => x bm4 + x am3 + x bm3
  | am4 => x am4 + x bm3
  | am2 => x am2 + x bp1 + x am1
  | bm2 => x bm2 + x am1
  | ap1 => x ap1 + x bp2 + x ap2
  | bm1 => x bm1 + x ap2
  | bp3 => x bp3 + x ap4 + x bp4
  | ap3 => x ap3 + x bp4
  | m2 => x m2 + x az + x p1 + x p2
  | m1 => x m1 + x p2
  | z => x z + x p2
  | i => x i

variable [CharP F 2]

theorem step_twice (x : Space F) : step (step x) = square x := by
  funext i
  cases i <;> simp only [step,square] <;> ring_nf <;>
    simp [CharTwo.two_eq_zero,show (3 : F) = 1 by
      rw [show (3:F) = 2+1 by ring,CharTwo.two_eq_zero,zero_add]]

theorem square_twice (x : Space F) : square (square x) = x := by
  funext i
  cases i <;> simp only [square] <;> ring_nf <;> simp [CharTwo.two_eq_zero]

theorem step_four (x : Space F) : step (step (step (step x))) = x := by
  rw [step_twice,step_twice,square_twice]

def short (F : Type*) [Field F] [CharP F 2] : Ambient F where
  toFun := step
  invFun x := step (step (step x))
  left_inv := step_four
  right_inv := step_four
  map_add' x y := by
    funext i
    cases i <;> simp only [step,Pi.add_apply] <;> abel
  map_smul' c x := by
    funext i
    cases i <;> simp only [step,Pi.smul_apply,RingHom.id_apply,smul_add]

theorem short_order : (short F)^4 = 1 ∧ (short F)^2 ≠ 1 := by
  constructor
  · exact LinearEquiv.ext step_four
  · intro he
    let x : Space F := fun i => if i = bm3 then 1 else 0
    have hh := congrArg (fun g : Ambient F => g x am4) he
    change step (step x) am4 = x am4 at hh
    rw [step_twice] at hh
    simp [square,x] at hh

end GI.Wilson
