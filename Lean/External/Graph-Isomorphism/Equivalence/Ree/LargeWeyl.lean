module

public import Equivalence.Ree.LargeOperators
public import Equivalence.Ree.LargePins

@[expose] public section

/-!
# Weyl operators in the 26-dimensional coordinates

We compute the action, including the signs and the Cartan block, from
the positive and negative simple root operators.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag
open GI.Wilson GI.Wilson.Point

namespace Large

variable {K : Type} [Field K] [CharP K 2]

theorem three_one : (3 : K) = 1 := by
  rw [show (3 : K) = 2 + 1 by ring, CharTwo.two_eq_zero, zero_add]

theorem four_zero : (4 : K) = 0 := by
  rw [show (4 : K) = 2 + 2 by ring, CharTwo.two_eq_zero, zero_add]

attribute [local simp] four_zero CharTwo.two_eq_zero CharTwo.neg_eq three_one

theorem negative0 (a : K) (v : Point → K) :
    rep K (yElement (0 : Fin 4) a) v = pos0 a (v ∘ reflect) ∘ reflect := by
  funext j
  rw [negative, positive0]
  rfl

def w0 (v : Point → K) : Point → K
  | m3 => v m2
  | m2 => v m3
  | p2 => v p3
  | p3 => v p2
  | am3 => v am2
  | am2 => v am3
  | ap2 => v ap3
  | ap3 => v ap2
  | bm3 => v bm2
  | bm2 => v bm3
  | bp2 => v bp3
  | bp3 => v bp2
  | j => v j

theorem weyl0 (v : Point → K) :
    rep K (weylElement .F4 K (0 : Fin 4)) v = w0 v := by
  erw [liftW_one, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [positive0, negative0]
  funext j
  cases j <;>
    simp [w0, pos0, reflect] <;> ring_nf <;> simp

theorem weyl0_inv (v : Point → K) :
    rep K (weylElement .F4 K (0 : Fin 4))⁻¹ v = w0 v := by
  erw [liftW_inv, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [positive0, negative0]
  funext j
  cases j <;>
    simp [w0, pos0, reflect] <;> ring_nf <;> simp

theorem negative1 (a : K) (v : Point → K) :
    rep K (yElement (1 : Fin 4) a) v = pos1 a (v ∘ reflect) ∘ reflect := by
  funext j
  rw [negative, positive1]
  rfl

def w1 (v : Point → K) : Point → K
  | m2 => v m1
  | m1 => v m2
  | p1 => v p2
  | p2 => v p1
  | am4 => v am3
  | am3 => v am4
  | ap3 => v ap4
  | ap4 => v ap3
  | bm2 => v bp1
  | bm1 => v bp2
  | bp1 => v bm2
  | bp2 => v bm1
  | j => v j

theorem weyl1 (v : Point → K) :
    rep K (weylElement .F4 K (1 : Fin 4)) v = w1 v := by
  erw [liftW_one, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [positive1, negative1]
  funext j
  cases j <;>
    simp [w1, pos1, reflect] <;> ring_nf <;> simp

theorem weyl1_inv (v : Point → K) :
    rep K (weylElement .F4 K (1 : Fin 4))⁻¹ v = w1 v := by
  erw [liftW_inv, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [positive1, negative1]
  funext j
  cases j <;>
    simp [w1, pos1, reflect] <;> ring_nf <;> simp

theorem negative2 (a : K) (v : Point → K) :
    rep K (yElement (2 : Fin 4) a) v = pos2 a (v ∘ reflect) ∘ reflect := by
  funext j
  rw [negative, positive2]
  rfl

def w2 (v : Point → K) : Point → K
  | m1 => v p1
  | z => v z + v az
  | p1 => v m1
  | am4 => v bm4
  | am3 => v bm3
  | am2 => v bm2
  | am1 => v bp1
  | ap1 => v bm1
  | ap2 => v bp2
  | ap3 => v bp3
  | ap4 => v bp4
  | bm4 => v am4
  | bm3 => v am3
  | bm2 => v am2
  | bm1 => v ap1
  | bp1 => v am1
  | bp2 => v ap2
  | bp3 => v ap3
  | bp4 => v ap4
  | j => v j

theorem weyl2 (v : Point → K) :
    rep K (weylElement .F4 K (2 : Fin 4)) v = w2 v := by
  erw [liftW_one, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [positive2, negative2]
  funext j
  cases j <;>
    simp [w2, pos2, reflect] <;> ring_nf <;> simp

theorem weyl2_inv (v : Point → K) :
    rep K (weylElement .F4 K (2 : Fin 4))⁻¹ v = w2 v := by
  erw [liftW_inv, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [positive2, negative2]
  funext j
  cases j <;>
    simp [w2, pos2, reflect] <;> ring_nf <;> simp

theorem negative3 (a : K) (v : Point → K) :
    rep K (yElement (3 : Fin 4) a) v = pos3 a (v ∘ reflect) ∘ reflect := by
  funext j
  rw [negative, positive3]
  rfl

def w3 (v : Point → K) : Point → K
  | m4 => v bm4
  | m3 => v bm3
  | m2 => v bm2
  | m1 => v bp1
  | p1 => v bm1
  | p2 => v bp2
  | p3 => v bp3
  | p4 => v bp4
  | am1 => v ap1
  | az => v z + v az
  | ap1 => v am1
  | bm4 => v m4
  | bm3 => v m3
  | bm2 => v m2
  | bm1 => v p1
  | bp1 => v m1
  | bp2 => v p2
  | bp3 => v p3
  | bp4 => v p4
  | j => v j

theorem weyl3 (v : Point → K) :
    rep K (weylElement .F4 K (3 : Fin 4)) v = w3 v := by
  erw [liftW_one, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [positive3, negative3]
  funext j
  cases j <;>
    simp [w3, pos3, reflect] <;> ring_nf <;> simp

theorem weyl3_inv (v : Point → K) :
    rep K (weylElement .F4 K (3 : Fin 4))⁻¹ v = w3 v := by
  erw [liftW_inv, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [positive3, negative3]
  funext j
  cases j <;>
    simp [w3, pos3, reflect] <;> ring_nf <;> simp

end Large

end GI.Equivalence.Ree
