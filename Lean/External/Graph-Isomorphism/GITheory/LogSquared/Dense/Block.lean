module

public import GITheory.LogSquared.Dense.Pairing

@[expose] public section

/-!
# Coordinate blocks and rectangular unipotent subgroups
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F : Type} [Field F] {a b k n r t : ℕ}
open Matrix
open scoped MatrixGroups
variable {c d : ℕ}

structure Block (F : Type) [Field F] (n a : ℕ) where
  put : Matrix (Fin n) (Fin a) F
  get : Matrix (Fin a) (Fin n) F
  split : get * put = 1

abbrev Rect (F : Type) (a b : ℕ) := Matrix (Fin a) (Fin b) F

namespace Block

variable (A : Block F n a) (B : Block F n b) (C : Block F n c) (D : Block F n d)

def entry (X : Rect F a b) := A.put * X * B.get

theorem cross (X : Rect F a b) (Y : Rect F c d) :
    entry A B X * entry C D Y = A.put * X * (B.get * C.put) * Y * D.get := by
  simp only [entry,Matrix.mul_assoc]

theorem compose (X : Rect F a b) (Y : Rect F b c) :
    entry A B X * entry B C Y = entry A C (X*Y) := by
  rw [cross,B.split,Matrix.mul_one,entry,Matrix.mul_assoc A.put]

theorem orthogonal (h : B.get * C.put = 0) (X : Rect F a b) (Y : Rect F c d) :
    entry A B X * entry C D Y = 0 := by
  rw [cross,h,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]

variable {A B C D}

def shear (h : B.get * A.put = 0) (X : Rect F a b) : SL(n,F) :=
  ⟨1 + entry A B X,by
    rw [entry,det_one_add_mul_comm,← Matrix.mul_assoc,h,Matrix.zero_mul,add_zero,det_one]⟩

theorem shear_val (h : B.get * A.put = 0) (X : Rect F a b) :
    (shear h X).val = 1 + entry A B X := rfl

theorem shear_add (h : B.get * A.put = 0) (X Y : Rect F a b) :
    shear h (X+Y) = shear h X * shear h Y := by
  apply Subtype.ext
  change (shear h (X+Y)).val = (shear h X).val * (shear h Y).val
  rw [shear_val,shear_val,shear_val,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
    Matrix.mul_one,orthogonal _ _ _ _ h,add_zero,entry,Matrix.mul_add,Matrix.add_mul,
    add_assoc,add_comm (entry A B Y)]
  rfl

theorem shear_zero (h : B.get * A.put = 0) : shear h 0 = 1 := by
  apply Subtype.ext
  rw [shear_val,entry,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  rfl

end Block
end GI.LogSquared.Dense
