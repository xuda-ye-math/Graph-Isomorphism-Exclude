module

public import GITheory.Group.Wilson.Action.Roots
public import GITheory.Group.Suzuki.Action.Bruhat

@[expose] public section

/-!
# The Suzuki blocks of the large Ree module

For the short root the 26 coordinates split into four fixed coordinates,
four rows of length four, and a six-dimensional alternating form.  In
characteristic two the two zero coordinates enter the form as its two
central entries, one of which uses their sum.
-/

namespace GI.Wilson.ShortCell

open Point Matrix

variable {F : Type*} [Field F]

def fixed (x : Space F) : Fin 4 → F := ![x m4,x m3,x p3,x p4]

def rows (x : Space F) : Suzuki.Mat F :=
  !![x bm4,x am4,x am3,x bm3;
     x am2,x bm2,x bp1,x am1;
     x ap1,x bm1,x bp2,x ap2;
     x bp3,x ap3,x ap4,x bp4]

def form (x : Space F) : Suzuki.Mat F :=
  !![0,x m2,x m1,x z;
     x m2,0,x z + x az,x p1;
     x m1,x z + x az,0,x p2;
     x z,x p1,x p2,0]

theorem coordinates {x y : Space F} (hf : fixed x = fixed y) (hr : rows x = rows y)
    (ha : form x = form y) : x = y := by
  have f (i : Fin 4) := congrFun hf i
  have r (i j : Fin 4) := congrArg (fun A : Suzuki.Mat F => A i j) hr
  have a (i j : Fin 4) := congrArg (fun A : Suzuki.Mat F => A i j) ha
  funext i
  cases i with
  | m4 => exact f 0
  | m3 => exact f 1
  | m2 => exact a 0 1
  | m1 => exact a 0 2
  | z => exact a 0 3
  | p1 => exact a 1 3
  | p2 => exact a 2 3
  | p3 => exact f 2
  | p4 => exact f 3
  | am4 => exact r 0 1
  | am3 => exact r 0 2
  | am2 => exact r 1 0
  | am1 => exact r 1 3
  | az =>
    have hz : x z = y z := a 0 3
    have he : x z + x az = y z + y az := a 1 2
    rw [hz] at he
    exact add_left_cancel he
  | ap1 => exact r 2 0
  | ap2 => exact r 2 3
  | ap3 => exact r 3 1
  | ap4 => exact r 3 2
  | bm4 => exact r 0 0
  | bm3 => exact r 0 3
  | bm2 => exact r 1 1
  | bm1 => exact r 2 1
  | bp1 => exact r 1 2
  | bp2 => exact r 2 2
  | bp3 => exact r 3 0
  | bp4 => exact r 3 3

/-- The matrix acts on rows from the right, so composition of the
ambient linear maps reverses the order of the four by four matrices. -/
structure Acts (g : Ambient F) (A : Suzuki.Mat F) : Prop where
  fix (x : Space F) : fixed (g x) = fixed x
  row (x : Space F) : rows (g x) = rows x * A
  alt (x : Space F) : form (g x) = Aᵀ * form x * A

variable {g h : Ambient F} {A B : Suzuki.Mat F}

theorem Acts.mul (hg : Acts g A) (hh : Acts h B) : Acts (g*h) (B*A) where
  fix x := by rw [mul_apply_eq_comp,hg.fix,hh.fix]
  row x := by rw [mul_apply_eq_comp,hg.row,hh.row,Matrix.mul_assoc]
  alt x := by
    rw [mul_apply_eq_comp,hg.alt,hh.alt,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

theorem Acts.eq (hg : Acts g A) (hh : Acts h A) : g = h := by
  apply LinearEquiv.ext
  intro x
  exact coordinates ((hg.fix x).trans (hh.fix x).symm)
    ((hg.row x).trans (hh.row x).symm) ((hg.alt x).trans (hh.alt x).symm)

theorem reversal : Acts (rho F) (Suzuki.T F) where
  fix _ := rfl
  row x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rows,rho,first,Suzuki.T,Matrix.mul_apply,Fin.sum_univ_four]
  alt x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [form,rho,first,Suzuki.T,Matrix.mul_apply,Fin.sum_univ_four]

end GI.Wilson.ShortCell
