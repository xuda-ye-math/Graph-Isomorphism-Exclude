module

public import Equivalence.Ree.SmallMatrices

@[expose] public section

/-!
# The three unipotent coordinates of the small Ree group

With t = π(x), the pinned coordinates are (t, π(y) + tx, π(z) + t²x).
This triangular change of variables is bijective over every field in
the catalogue. The six root factors below have the same order as in
the upstream fixed-point theorem.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag
open GI.Simple.ClassicalBridge Matrix

namespace Small

variable {K : Type} [Field K]

def shiftWord (π : K ≃+* K) (x y z : K) : adjointGroup .G2 K :=
  let s := weylElement .G2 K (0 : Fin 2)
  let t := weylElement .G2 K (1 : Fin 2)
  let X := xElement (τ := .G2) (0 : Fin 2) (K := K)
  let Y := xElement (τ := .G2) (1 : Fin 2) (K := K)
  Y (π x) * X x * (s * Y (π y + π x * x) * s⁻¹) *
    (t * s * Y (π z + π x ^ 2 * x) * (t * s)⁻¹) *
    (t * X y * t⁻¹) * (s * t * X z * (s * t)⁻¹)

variable [CharP K 3] {π : K ≃+* K}

attribute [local simp] three_zero four_one two_neg_one

set_option maxHeartbeats 2200000 in
theorem image_shift (π : K ≃+* K) (x y z : K) :
    matrix K (shiftWord π x y z) = (GI.Ree.shift π x y z).val := by
  apply matrix_ext
  intro v
  rw [GI.Ree.shift_matrix]
  simp only [shiftWord, _root_.mul_inv_rev, map_mul, mul_apply_eq_comp, positive0, positive1,
    weyl0, weyl1, weyl0_inv, weyl1_inv]
  funext j
  fin_cases j <;>
    simp [signs, w0, w1, w0inv, w1inv, pos0, pos1, mulVec, dotProduct,
      Fin.sum_univ_seven] <;>
    ring_nf <;> simp

variable [Finite K] {a : ℕ}

local notation "π₀" => iterateFrobeniusEquiv K 3 a

theorem shiftWord_val (h : GI.Ree.Twist π₀) (x y z : K) :
    (shiftWord π₀ x y z).val =
      smallReeCoord a K (π₀ x) (π₀ y + π₀ x * x) (π₀ z + π₀ x ^ 2 * x) := by
  have he (u : K) : smallReeSigma a (π₀ u) = u := by
    rw [smallReeSigma, Nat.mul_comm, pow_mul, ← iterateFrobeniusEquiv_def]
    exact h u
  have hb : smallReeSigma a (π₀ y + π₀ x * x) - π₀ x ^ 3 * x = y := by
    have h₁ := he (y + x * π₀ x ^ 3)
    rw [map_add, map_mul, h.cube] at h₁
    rw [h₁, mul_comm x, add_sub_cancel_right]
  have hc : smallReeSigma a (π₀ z + π₀ x ^ 2 * x) - π₀ x ^ 3 * x ^ 2 = z := by
    have h₂ := he (z + x ^ 2 * π₀ x ^ 3)
    rw [map_add, map_mul, map_pow, h.cube] at h₂
    rw [h₂, mul_comm (x ^ 2), add_sub_cancel_right]
  rw [smallReeCoord, he, hb, hc, pin0, pin1, pin2, pin3, pin4, pin5]
  rfl

end Small

end GI.Equivalence.Ree
