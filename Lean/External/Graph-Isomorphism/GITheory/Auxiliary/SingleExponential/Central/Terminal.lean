module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# Two tests at the terminal copies

Rotating coordinates and projecting onto the first one force a scalar
on each matrix block. The number of tests is independent of the dimension.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Terminal

open Equiv Matrix
open scoped Kronecker

variable {B M F : Type} [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M] [Field F]
    {n : ℕ} (e : M ≃ Fin n)

def next : Perm M := e.permCongr.symm (finRotate n)

omit [Fintype M] [DecidableEq M] in
theorem next_apply (x : M) : e (next e x) = finRotate n (e x) := e.apply_symm_apply _

omit [Fintype M] [DecidableEq M] in
theorem visit (x y : M) : ∃ r : ℕ, (next e)^[r] x = y := by
  have h (r : ℕ) : e ((next e)^[r] x) = (finRotate n)^[r] (e x) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply',next_apply,ih,Function.iterate_succ_apply']
  let := (e x).neZero
  let k := e y - e x
  refine ⟨k.val,e.injective ?_⟩
  rw [h,← finCycle_eq_finRotate_iterate,finCycle_apply]
  exact add_sub_cancel _ _

def rotate : Matrix M M F := Matrix.of fun i j => if next e i = j then 1 else 0

def gate : Matrix M M F := Matrix.diagonal fun i => if (e i).val = 0 then 1 else 0

variable (A : Matrix M M F)

theorem turn (h : rotate e * A = A * rotate e) (i j : M) :
    A (next e i) (next e j) = A i j := by
  have he := congrArg (fun T : Matrix M M F => T i (next e j)) h
  simpa [Matrix.mul_apply,rotate] using he

theorem zero (h : gate e * A = A * gate e) {i j : M} (hi : (e i).val = 0) (hj : i ≠ j) :
    A i j = 0 := by
  have h' : (e j).val ≠ 0 := fun he => hj (e.injective (Fin.ext (hi.trans he.symm)))
  have he := congrArg (fun T : Matrix M M F => T i j) h
  simpa [gate,Matrix.diagonal_mul,Matrix.mul_diagonal,hi,h'] using he

theorem scalar (hg : gate e * A = A * gate e) (hr : rotate e * A = A * rotate e)
    (k : M) (hk : (e k).val = 0) (i j : M) :
    A i j = A k k * (1 : Matrix M M F) i j := by
  obtain ⟨r,hr'⟩ := visit e i k
  have he (m : ℕ) : A ((next e)^[m] i) ((next e)^[m] j) = A i j := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',turn e A hr,ih]
  rw [← he r,hr',Matrix.one_apply]
  by_cases hij : i = j
  · rw [ite_eq_left hij,hij.symm,hr',mul_one]
  rw [ite_eq_right hij,mul_zero]
  exact zero e A hg hk (fun h => hij ((next e).injective.iterate r (hr'.trans h)))

def block (S : Matrix (B × M) (B × M) F) (i j : B) : Matrix M M F :=
  S.submatrix (Prod.mk i) (Prod.mk j)

omit [DecidableEq M] in
theorem block_left (S : Matrix (B × M) (B × M) F) (i j : B) :
    block ((1 : Matrix B B F) ⊗ₖ A * S) i j = A * block S i j := by
  ext x y
  simp [block,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

omit [DecidableEq M] in
theorem block_right (S : Matrix (B × M) (B × M) F) (i j : B) :
    block (S * (1 : Matrix B B F) ⊗ₖ A) i j = block S i j * A := by
  ext x y
  simp [block,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

omit [DecidableEq M] in
theorem commute (S : Matrix (B × M) (B × M) F) (i j : B)
    (h : (1 : Matrix B B F) ⊗ₖ A * S = S * (1 : Matrix B B F) ⊗ₖ A) :
    A * block S i j = block S i j * A := by
  rw [← block_left,← block_right,h]

theorem forced [Nonempty M] (S : Matrix (B × M) (B × M) F)
    (hg : (1 : Matrix B B F) ⊗ₖ gate e * S = S * (1 : Matrix B B F) ⊗ₖ gate e)
    (hr : (1 : Matrix B B F) ⊗ₖ rotate e * S = S * (1 : Matrix B B F) ⊗ₖ rotate e) :
    ∃ U : Matrix B B F, S = U ⊗ₖ (1 : Matrix M M F) := by
  obtain ⟨a⟩ := ‹Nonempty M›
  let := (e a).neZero
  let k := e.symm 0
  refine ⟨Matrix.of fun i j => S (i,k) (j,k),?_⟩
  ext ⟨i,x⟩ ⟨j,y⟩
  exact scalar e (block S i j) (commute _ _ i j hg) (commute _ _ i j hr)
    k (by simp [k]) x y

end GI.Auxiliary.SingleExponential.Central.Terminal
