module

public import GITheory.Group.Chevalley.Intermediate

@[expose] public section

/-!
# Long-root matrices in the 26-dimensional large Ree model

The basis and the element at parameter one are taken from
[Wilson, §§2, 4–5](https://webspace.maths.qmul.ac.uk/r.a.wilson/pubs_files/ReeF4alg.pdf#page=7).
An unmarked name denotes an unprimed coordinate, `a` a primed one
and `b` a doubly primed one. We use the quotient basis in which the
doubly primed zero vector is the sum of the two remaining zero
vectors. The formulas below act on column vectors.
-/

namespace GI.Wilson

inductive Point
  | m4 | m3 | m2 | m1 | z | p1 | p2 | p3 | p4
  | am4 | am3 | am2 | am1 | az | ap1 | ap2 | ap3 | ap4
  | bm4 | bm3 | bm2 | bm1 | bp1 | bp2 | bp3 | bp4
  deriving DecidableEq

open Point

instance : Fintype Point where
  elems := {m4,m3,m2,m1,z,p1,p2,p3,p4,
    am4,am3,am2,am1,az,ap1,ap2,ap3,ap4,
    bm4,bm3,bm2,bm1,bp1,bp2,bp3,bp4}
  complete i := by cases i <;> decide

theorem points : Fintype.card Point = 26 := by decide

abbrev Space (F : Type*) := Point → F
abbrev Ambient (F : Type*) [Field F] := Space F ≃ₗ[F] Space F

variable {F : Type*} [Field F] (τ : F ≃+* F)

def shear (u : F) (x : Space F) : Space F
  | m4 => x m4 + u*x bm4
  | bp4 => x bp4 + u*x p4
  | bp1 => x bp1 + u*x m1
  | p1 => x p1 + u*x bm1
  | am3 => x am3 + τ u*x am2
  | ap2 => x ap2 + τ u*x ap3
  | am1 => x am1 + u*x z + u^2*x ap1
  | az => x az + u*x ap1
  | bm2 => x bm2 + u*x m2
  | m3 => x m3 + τ u*x m2
  | bm3 => x bm3 + (u*τ u)*x m2 + τ u*x bm2 + u*x m3
  | bp2 => x bp2 + τ u*x bp3
  | p3 => x p3 + u*x bp3
  | p2 => x p2 + (u*τ u)*x bp3 + u*x bp2 + τ u*x p3
  | i => x i

theorem shear_zero (x : Space F) : shear τ 0 x = x := by
  funext i
  cases i <;> simp [shear]

variable [CharP F 2]

theorem shear_add (u v : F) (x : Space F) :
    shear τ (u+v) x = shear τ u (shear τ v x) := by
  funext i
  cases i <;> simp only [shear,map_add,CharTwo.add_sq] <;> ring

def long (u : F) : Ambient F where
  toFun := shear τ u
  map_add' x y := by
    funext i
    cases i <;> simp only [shear,Pi.add_apply] <;> ring
  map_smul' c x := by
    funext i
    cases i <;> simp only [shear,Pi.smul_apply,RingHom.id_apply,smul_eq_mul] <;> ring
  invFun := shear τ u
  left_inv x := by rw [← shear_add,CharTwo.add_self_eq_zero,shear_zero]
  right_inv x := by rw [← shear_add,CharTwo.add_self_eq_zero,shear_zero]

theorem long_apply (u : F) (x : Space F) : long τ u x = shear τ u x := rfl

theorem long_add (u v : F) : long τ (u+v) = long τ u * long τ v :=
  LinearEquiv.ext (shear_add τ u v)

theorem long_ne (u : F) (hu : u ≠ 0) : long τ u ≠ 1 := by
  intro he
  let x : Space F := fun j => if j = bm4 then 1 else 0
  have ht := congrArg (fun g : Ambient F => g x m4) he
  change shear τ u x m4 = x m4 at ht
  exact hu (by simpa [shear,x] using ht)

end GI.Wilson
