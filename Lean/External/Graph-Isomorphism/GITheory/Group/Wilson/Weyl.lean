module

public import GITheory.Group.Wilson.Long

@[expose] public section

/-!
# The Weyl generators on the quotient basis

We use the two coordinate involutions in
[Wilson, §2](https://webspace.maths.qmul.ac.uk/r.a.wilson/pubs_files/ReeF4alg.pdf#page=3).
The swap of the unprimed and doubly primed zero vectors becomes
a shear on the two coordinates retained in the quotient.
-/

namespace GI.Wilson

open Point
variable {F : Type*} [Field F]

def first : Point → Point
  | m1 => p1 | p1 => m1
  | m2 => p2 | p2 => m2
  | am4 => am3 | am3 => am4
  | am2 => am1 | am1 => am2
  | ap1 => ap2 | ap2 => ap1
  | ap3 => ap4 | ap4 => ap3
  | bm4 => bm3 | bm3 => bm4
  | bm2 => bp1 | bp1 => bm2
  | bm1 => bp2 | bp2 => bm1
  | bp3 => bp4 | bp4 => bp3
  | i => i

theorem first_twice (i : Point) : first (first i) = i := by cases i <;> rfl

def rho (F : Type*) [Field F] : Ambient F where
  toFun x i := x (first i)
  invFun x i := x (first i)
  left_inv x := funext fun i => congrArg x (first_twice i)
  right_inv x := funext fun i => congrArg x (first_twice i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def second : Point → Point
  | m4 => bm4 | bm4 => m4
  | m1 => bp1 | bp1 => m1
  | p1 => bm1 | bm1 => p1
  | p4 => bp4 | bp4 => p4
  | m3 => bm2 | bm2 => m3
  | m2 => bm3 | bm3 => m2
  | p3 => bp2 | bp2 => p3
  | p2 => bp3 | bp3 => p2
  | am3 => am2 | am2 => am3
  | am1 => ap1 | ap1 => am1
  | ap2 => ap3 | ap3 => ap2
  | i => i

def swap (x : Space F) : Space F
  | az => x az + x z
  | i => x (second i)

theorem swap_twice [CharP F 2] (x : Space F) : swap (swap x) = x := by
  funext i
  cases i <;> simp only [swap,second,add_assoc,CharTwo.add_self_eq_zero,add_zero]

def sigma (F : Type*) [Field F] [CharP F 2] : Ambient F where
  toFun := swap
  invFun := swap
  left_inv := swap_twice
  right_inv := swap_twice
  map_add' x y := by
    funext i
    cases i <;> simp only [swap,Pi.add_apply]; abel
  map_smul' c x := by
    funext i
    cases i <;> simp only [swap,RingHom.id_apply,Pi.smul_apply,smul_add]

theorem dihedral [CharP F 2] :
    (rho F * sigma F)^8 = 1 ∧ (rho F * sigma F)^4 ≠ 1 := by
  have hf (x : Space F) :
      ((rho F * sigma F)^2) x = fun i => swap (fun j => swap x (first j)) (first i) := rfl
  have ht (x : Space F) :
      ((rho F * sigma F)^4) x = ((rho F * sigma F)^2) (((rho F * sigma F)^2) x) := by
    rw [show (4:ℕ) = 2+2 by decide,pow_add,mul_apply_eq_comp]
  constructor
  · apply LinearEquiv.ext
    intro x
    rw [show (8:ℕ) = 4+4 by decide,pow_add,mul_apply_eq_comp,ht,ht,hf,hf,hf,hf]
    change _ = x
    funext i
    cases i <;> simp only [first,second,swap,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  · intro he
    let x : Space F := fun i => if i = m4 then 1 else 0
    have hm := congrArg (fun g : Ambient F => g x m4) he
    change ((rho F * sigma F)^4) x m4 = x m4 at hm
    rw [ht,hf,hf] at hm
    simp [first,second,swap,x] at hm

end GI.Wilson
