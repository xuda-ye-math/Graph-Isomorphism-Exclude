module

public import GITheory.Group.Wilson.Action.Binary.Rows

@[expose] public section

/-!
# Checking words in the unit-parameter root generators

In characteristic two both simple generators at parameter one use
only sums of input coordinates. Rotate these two binary row operations
and evaluate a word by repeated row operations.
-/

namespace GI.Wilson.Binary

open Point

def shortRows (r : Rows) : Rows
  | bm4 => r bm4 ^^^ r am4 ^^^ r am3 ^^^ r bm3
  | am4 => r am4 ^^^ r am3
  | am3 => r am3 ^^^ r bm3
  | am2 => r am2 ^^^ r bm2 ^^^ r bp1 ^^^ r am1
  | bm2 => r bm2 ^^^ r bp1
  | bp1 => r bp1 ^^^ r am1
  | ap1 => r ap1 ^^^ r bm1 ^^^ r bp2 ^^^ r ap2
  | bm1 => r bm1 ^^^ r bp2
  | bp2 => r bp2 ^^^ r ap2
  | bp3 => r bp3 ^^^ r ap3 ^^^ r ap4 ^^^ r bp4
  | ap3 => r ap3 ^^^ r ap4
  | ap4 => r ap4 ^^^ r bp4
  | m2 => r m2 ^^^ r m1 ^^^ r p1 ^^^ r p2
  | m1 => r m1 ^^^ r az ^^^ r p1
  | z => r z ^^^ r p1 ^^^ r p2
  | p1 => r p1 ^^^ r p2
  | i => r i

def longRows (r : Rows) : Rows
  | m4 => r m4 ^^^ r bm4
  | bp4 => r bp4 ^^^ r p4
  | bp1 => r bp1 ^^^ r m1
  | p1 => r p1 ^^^ r bm1
  | am3 => r am3 ^^^ r am2
  | ap2 => r ap2 ^^^ r ap3
  | am1 => r am1 ^^^ r z ^^^ r ap1
  | az => r az ^^^ r ap1
  | bm2 => r bm2 ^^^ r m2
  | m3 => r m3 ^^^ r m2
  | bm3 => r bm3 ^^^ r m2 ^^^ r bm2 ^^^ r m3
  | bp2 => r bp2 ^^^ r bp3
  | p3 => r p3 ^^^ r bp3
  | p2 => r p2 ^^^ r bp3 ^^^ r bp2 ^^^ r p3
  | i => r i

def rootRows (i : Fin 16) (r : Rows) : Rows :=
  turnsOf (turns i) ((if i.val % 2 = 0 then shortRows else longRows)
    (turnsOf (8 - turns i) r))

def matrix (w : List (Fin 16)) : Rows := w.foldr rootRows basis

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

theorem read_short (x : Space F) (r : Rows) : read x (shortRows r) = short F (read x r) := by
  funext i
  change eval x (shortRows r i) = step (read x r) i
  cases i <;> simp only [step,shortRows,read,eval_xor]

theorem read_long (τ : F ≃+* F) (x : Space F) (r : Rows) :
    read x (longRows r) = long τ 1 (read x r) := by
  funext i
  cases i <;> simp [longRows,read,eval_xor,long_apply,shear]

theorem read_root (hτ : Twist τ) (i : Fin 16) (x : Space F) (r : Rows) :
    read x (rootRows i r) = rootElt hτ i 1 1 (read x r) := by
  have ht : (turn F ^ turns i)⁻¹ = turn F ^ (8 - turns i) := by
    apply inv_eq_of_mul_eq_one_right
    have hi : turns i ≤ 8 := by fin_cases i <;> decide
    rw [← pow_add,Nat.add_sub_of_le hi,turn_eight]
  rw [rootRows,read_turns,rootElt,spin,mul_apply_eq_comp,mul_apply_eq_comp,ht]
  split
  · rw [read_short,read_turns,swift_one]
  rw [read_long τ,read_turns]

variable [Finite F]

def seed (hτ : Twist τ) (i : Fin 16) : group τ := elem hτ i 1 1

def word (hτ : Twist τ) (w : List (Fin 16)) : group τ := (w.map (seed hτ)).prod

theorem word_action (hτ : Twist τ) (w : List (Fin 16)) (x : Space F) :
    read x (matrix w) = (word hτ w).val x := by
  induction w with
  | nil => exact read_basis x
  | cons i w ih =>
    change read x (rootRows i (matrix w)) = rootElt hτ i 1 1 ((word hτ w).val x)
    rw [read_root hτ,ih]

theorem word_eq (hτ : Twist τ) {u v : List (Fin 16)} (he : matrix u = matrix v) :
    word hτ u = word hτ v := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  rw [← word_action,← word_action,he]

end GI.Wilson.Binary
