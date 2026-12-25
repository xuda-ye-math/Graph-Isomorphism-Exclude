module

public import GITheory.Group.Simple.Alternating.Pair

@[expose] public section

/-!
# Six-letter templates in every characteristic

Use a cycle of length three except in characteristic three.
An even permutation reversing the cycle is included in each template.
-/

namespace GI.Abelian.Letters

open Equiv
open scoped commutatorElement

structure Template (n : ℕ) where
  x : Perm (Fin 6)
  y : Perm (Fin 6)
  even_x : Perm.sign x = 1
  even_y : Perm.sign y = 1
  order : x^n = 1
  involution : y^2 = 1
  reverse : MulAut.conj y x = x⁻¹
  moves : ⁅x,y⁆^2 ≠ 1

def three : Template 3 where
  x := swap 0 1 * swap 1 2
  y := swap 1 2 * swap 3 4
  even_x := by simp [Perm.sign_swap']
  even_y := by simp [Perm.sign_swap']
  order := by decide
  involution := by decide
  reverse := by decide
  moves := by decide

set_option maxRecDepth 1600 in
def five : Template 5 where
  x := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4
  y := swap 1 4 * swap 2 3
  even_x := by simp [Perm.sign_swap']
  even_y := by simp [Perm.sign_swap']
  order := by decide
  involution := by decide
  reverse := by decide
  moves := by decide

def order (F : Type*) [Field F] [DecidableEq F] := if (3 : F) = 0 then 5 else 3

def template (F : Type*) [Field F] [DecidableEq F] : Template (order F) := by
  unfold order
  split
  · exact five
  · exact three

theorem order_nonzero (F : Type*) [Field F] [DecidableEq F] : (order F : F) ≠ 0 := by
  unfold order
  split
  · rename_i h
    intro he
    have e : (1 : F) = (3 : F) + 3 - (↑(5 : ℕ) : F) := by norm_num
    rw [h,he,add_zero,sub_zero] at e
    exact one_ne_zero e
  · rename_i h
    simpa using h

end GI.Abelian.Letters
