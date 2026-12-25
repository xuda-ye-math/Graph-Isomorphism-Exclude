module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Reading block equations after a prescribed permutation

Multiplying against a matrix with one allowed block per block row and
column extracts a single summand. This applies to arbitrary rectangular
operators between the two families of blocks.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Slices

open Matrix Equiv

variable {F I J P Q : Type}

def table (A : I → J → Matrix P Q F) : Matrix (I × P) (J × Q) F :=
  Matrix.of fun x y => A x.1 y.1 x.2 y.2

def take (A : Matrix (I × P) (J × Q) F) (i : I) (j : J) : Matrix P Q F :=
  A.submatrix (Prod.mk i) (Prod.mk j)

@[simp] theorem take_table (A : I → J → Matrix P Q F) (i : I) (j : J) :
    take (table A) i j = A i j := rfl

theorem ext {A D : Matrix (I × P) (J × Q) F}
    (h : ∀ i j, take A i j = take D i j) : A = D := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrArg (fun U : Matrix P Q F => U x y) (h i j)

variable [Field F] [DecidableEq I] [DecidableEq J]
  (e : Perm I) (d : Perm J) (S : I → Matrix P P F) (V : J → Matrix Q Q F)

def moving := table fun i j => if e i = j then S i else 0

@[simp] theorem take_moving (i j : I) :
    take (moving e S) i j = if e i = j then S i else 0 := rfl

@[simp] theorem allowed (i : I) : take (moving e S) i (e i) = S i := by simp

theorem inj {A D : I → Matrix P P F} (h : moving e A = moving e D) : A = D := by
  funext i
  rw [← allowed e A i,← allowed e D i,h]

private theorem apply_if (p : Prop) [Decidable p] (A : Matrix P P F) (i j : P) :
    (if p then A else 0) i j = if p then A i j else 0 := by split <;> rfl

variable [Fintype I] [Fintype J] [Fintype P] [Fintype Q]

omit [DecidableEq I] [Fintype I] [Fintype P] in
theorem right (A : I → J → Matrix P Q F) (i : I) (j : J) :
    take (table A * moving d V) i (d j) = A i j * V j := by
  ext x y
  simp [take,table,moving,Matrix.mul_apply,Fintype.sum_prod_type,apply_if]

omit [DecidableEq J] [Fintype J] [Fintype Q] in
theorem left (A : I → J → Matrix P Q F) (i : I) (j : J) :
    take (moving e S * table A) i j = S i * A (e i) j := by
  ext x y
  simp [take,table,moving,Matrix.mul_apply,Fintype.sum_prod_type,apply_if]

theorem relation (A D : I → J → Matrix P Q F) :
    table A * moving d V = moving e S * table D ↔
      ∀ i j, A i j * V j = S i * D (e i) (d j) := by
  constructor
  · intro h i j
    rw [← right,← left,h]
  intro h
  apply ext
  intro i k
  obtain ⟨j,rfl⟩ := d.surjective k
  rw [right,left,h]

variable [DecidableEq P]

def mark (P : Type) [DecidableEq P] (f : I → F) : Matrix (I × P) (I × P) F :=
  Matrix.diagonal fun i => f i.1

theorem marks (f g : I → F) (W : Matrix (I × P) (I × P) F) :
    mark P f * W = W * mark P g ↔
      ∀ i j, f i = g j ∨ take W i j = 0 := by
  constructor
  · intro h i j
    by_cases he : f i = g j
    · exact .inl he
    right
    ext x y
    have h' := congrArg (fun A : Matrix (I × P) (I × P) F => A (i,x) (j,y)) h
    simp only [mark,Matrix.diagonal_mul,Matrix.mul_diagonal] at h'
    rw [mul_comm _ (g j)] at h'
    exact (mul_eq_mul_right_iff.mp h').resolve_left he
  intro h
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [mark,mark,Matrix.diagonal_mul,Matrix.mul_diagonal]
  change f i * W (i,x) (j,y) = _ * g j
  rcases h i j with h|h
  · rw [h,mul_comm]
  have he : W (i,x) (j,y) = 0 := congrArg (fun A : Matrix P P F => A x y) h
  rw [he,mul_zero,zero_mul]

theorem track {L : Type} (f g : L → I → F)
    (sep : ∀ i j, (∀ l, f l i = g l j) ↔ e i = j)
    (W : Matrix (I × P) (I × P) F) :
    (∀ l, mark P (f l) * W = W * mark P (g l)) ↔ ∃ U, W = moving e U := by
  constructor
  · intro h
    refine ⟨fun i => take W i (e i),ext fun i j => ?_⟩
    rw [take_moving]
    split
    · next he => rw [he]
    next he =>
      by_contra h'
      exact he ((sep i j).mp fun l => ((marks _ _ _).mp (h l) i j).resolve_right h')
  rintro ⟨U,rfl⟩ l
  apply (marks _ _ _).mpr
  intro i j
  by_cases he : e i = j
  · exact .inl ((sep i j).mpr he l)
  exact .inr (by rw [take_moving,ite_eq_right he])

end GI.Auxiliary.SingleExponential.Central.Slices
