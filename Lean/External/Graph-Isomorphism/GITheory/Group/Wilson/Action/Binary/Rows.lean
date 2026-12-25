module

public import GITheory.Group.Wilson.Action.Membership

@[expose] public section

/-!
# Binary rows as natural numbers

A binary row acts on a vector in any field of characteristic two.
The evaluation of a bitwise exclusive-or is the sum of the two
evaluations. This allows closed row identities to be checked by
the Lean kernel independently of the ambient field.
-/

namespace GI.Wilson.Binary

open Point

abbrev Rows := Point → ℕ

def index : Point → ℕ
  | m4 => 0 | m3 => 1 | m2 => 2 | m1 => 3 | z => 4
  | p1 => 5 | p2 => 6 | p3 => 7 | p4 => 8
  | am4 => 9 | am3 => 10 | am2 => 11 | am1 => 12 | az => 13
  | ap1 => 14 | ap2 => 15 | ap3 => 16 | ap4 => 17
  | bm4 => 18 | bm3 => 19 | bm2 => 20 | bm1 => 21
  | bp1 => 22 | bp2 => 23 | bp3 => 24 | bp4 => 25

theorem index_injective : Function.Injective index := by
  intro i j
  cases i <;> cases j <;> decide

def basis : Rows := fun i => 2 ^ index i

variable {F : Type*} [Field F]

def eval (x : Space F) (r : ℕ) := ∑ i : Point, if r.testBit (index i) then x i else 0

def read (x : Space F) (r : Rows) : Space F := fun i => eval x (r i)

theorem read_basis (x : Space F) : read x basis = x := by
  funext i
  simp [read,eval,basis,Nat.testBit_two_pow,index_injective.eq_iff]

variable [CharP F 2]

theorem eval_xor (x : Space F) (a b : ℕ) : eval x (a ^^^ b) = eval x a + eval x b := by
  unfold eval
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases a.testBit (index i) <;> cases b.testBit (index i) <;>
    simp [CharTwo.add_self_eq_zero]

def toggle (r : Rows) : Rows
  | az => r az ^^^ r z
  | i => r (second i)

def rotate (r : Rows) : Rows := fun i => toggle r (first i)

def turnsOf : ℕ → Rows → Rows
  | 0, r => r
  | k+1, r => rotate (turnsOf k r)

theorem read_rotate (x : Space F) (r : Rows) : read x (rotate r) = turn F (read x r) := by
  funext i
  change eval x (toggle r (first i)) = swap (read x r) (first i)
  cases first i <;> first | rfl | exact eval_xor _ _ _

theorem read_turns (x : Space F) (k : ℕ) (r : Rows) :
    read x (turnsOf k r) = (turn F ^ k) (read x r) := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [turnsOf,read_rotate,ih,pow_succ',mul_apply_eq_comp]

end GI.Wilson.Binary
