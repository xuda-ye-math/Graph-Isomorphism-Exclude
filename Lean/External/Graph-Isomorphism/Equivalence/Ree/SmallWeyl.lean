module

public import Equivalence.Ree.SmallOperators
public import Equivalence.Ree.SmallPins

@[expose] public section

/-!
# Weyl operators in the 7-dimensional coordinates

We compute the action, including the signs and the Cartan block, from
the positive and negative simple root operators.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag

namespace Small

variable {K : Type} [Field K] [CharP K 3]

theorem two_neg_one : (2 : K) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  rw [show (2 : K) + 1 = 3 by ring]
  simpa using CharP.cast_eq_zero K 3

theorem three_zero : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3

theorem four_one : (4 : K) = 1 := by
  rw [show (4 : K) = 3 + 1 by ring, three_zero, zero_add]

attribute [local simp] three_zero four_one two_neg_one

theorem negative0 (a : K) (v : Fin 7 → K) :
    rep K (yElement (0 : Fin 2) a) v = pos0 a (v ∘ reflect) ∘ reflect := by
  funext j
  rw [negative, positive0]
  rfl

def w0 (v : Fin 7 → K) : Fin 7 → K
  | 0 => v 0
  | 1 => v 2
  | 2 => -v 1
  | 3 => v 3
  | 4 => v 5
  | 5 => -v 4
  | 6 => v 6

theorem weyl0 (v : Fin 7 → K) :
    rep K (weylElement .G2 K (0 : Fin 2)) v = w0 v := by
  erw [liftW_one, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [positive0, negative0]
  funext j
  fin_cases j <;> simp [w0, pos0, reflect]

def w0inv (v : Fin 7 → K) : Fin 7 → K
  | 0 => v 0
  | 1 => -v 2
  | 2 => v 1
  | 3 => v 3
  | 4 => -v 5
  | 5 => v 4
  | 6 => v 6

theorem weyl0_inv (v : Fin 7 → K) :
    rep K (weylElement .G2 K (0 : Fin 2))⁻¹ v = w0inv v := by
  erw [liftW_inv, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [positive0, negative0]
  funext j
  fin_cases j <;> simp [w0inv, pos0, reflect]

theorem negative1 (a : K) (v : Fin 7 → K) :
    rep K (yElement (1 : Fin 2) a) v = pos1 a (v ∘ reflect) ∘ reflect := by
  funext j
  rw [negative, positive1]
  rfl

def w1 (v : Fin 7 → K) : Fin 7 → K
  | 0 => -v 1
  | 1 => v 0
  | 2 => v 4
  | 3 => -v 3
  | 4 => v 2
  | 5 => -v 6
  | 6 => v 5

theorem weyl1 (v : Fin 7 → K) :
    rep K (weylElement .G2 K (1 : Fin 2)) v = w1 v := by
  erw [liftW_one, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [positive1, negative1]
  funext j
  fin_cases j <;> simp [w1, pos1, reflect] <;> ring_nf <;> simp

def w1inv (v : Fin 7 → K) : Fin 7 → K
  | 0 => v 1
  | 1 => -v 0
  | 2 => v 4
  | 3 => -v 3
  | 4 => v 2
  | 5 => v 6
  | 6 => -v 5

theorem weyl1_inv (v : Fin 7 → K) :
    rep K (weylElement .G2 K (1 : Fin 2))⁻¹ v = w1inv v := by
  erw [liftW_inv, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [positive1, negative1]
  funext j
  fin_cases j <;> simp [w1inv, pos1, reflect] <;> ring_nf <;> simp

end Small

end GI.Equivalence.Ree
