module

public import Equivalence.Ree.LargeWeyl
public import GITheory.Group.Wilson.Action.Short.Basic
public import GITheory.Group.Wilson.Action.Opposite

@[expose] public section

/-!
# Comparison with Wilson's matrices

Use the orbit {0,3} for the long root and {1,2} for the short root.
In the latter, the two factorizations order their coordinates differently.
The associated shear of the second parameter is an involution.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag
open GI.Wilson GI.Wilson.Point

namespace Large

variable {K : Type} [Field K] [CharP K 2]

theorem orbit_zero :
    rep K (orbitLift .F4 K (0 : Fin 2)) = sigma K := by
  have he : orbitLift .F4 K (0 : Fin 2) =
      weylElement .F4 K (0 : Fin 4) * weylElement .F4 K (3 : Fin 4) := by
    apply Subtype.ext
    exact (orbitLift_val .F4 (0 : Fin 2)).trans canonicalRep_F4_fixedOrbitElement_zero
  rw [he, map_mul]
  apply LinearEquiv.ext
  intro v
  rw [mul_apply_eq_comp, weyl3, weyl0]
  change _ = swap v
  funext j
  cases j <;> simp only [w0, w3, swap, second, add_comm]

theorem orbit_one :
    rep K (orbitLift .F4 K (1 : Fin 2)) = rho K := by
  have he : orbitLift .F4 K (1 : Fin 2) =
      weylElement .F4 K (1 : Fin 4) * (weylElement .F4 K (2 : Fin 4) *
      (weylElement .F4 K (1 : Fin 4) * weylElement .F4 K (2 : Fin 4))) := by
    unfold orbitLift
    change ([weylElement .F4 K (1 : Fin 4), weylElement .F4 K (2 : Fin 4),
      weylElement .F4 K (1 : Fin 4), weylElement .F4 K (2 : Fin 4)]).prod = _
    simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [he]
  apply LinearEquiv.ext
  intro v
  simp only [map_mul, mul_apply_eq_comp, weyl1, weyl2]
  change _ = fun j => v (first j)
  funext j
  cases j <;> simp only [w1, w2, first, add_assoc, CharTwo.add_self_eq_zero, add_zero]

variable {τ : K ≃+* K}

def longWord (τ : K ≃+* K) (u : K) : adjointGroup .F4 K :=
  xElement (τ := .F4) (0 : Fin 4) (τ u) * xElement (τ := .F4) (3 : Fin 4) u

def shortWord (τ : K ≃+* K) (a b : K) : adjointGroup .F4 K :=
  xElement (τ := .F4) (2 : Fin 4) a * xElement (τ := .F4) (1 : Fin 4) (τ a) *
    (weylElement .F4 K (1 : Fin 4) * xElement (τ := .F4) (2 : Fin 4) (b + a * τ a) *
      (weylElement .F4 K (1 : Fin 4))⁻¹) *
    (weylElement .F4 K (2 : Fin 4) * xElement (τ := .F4) (1 : Fin 4) (τ b) *
      (weylElement .F4 K (2 : Fin 4))⁻¹)

theorem image_long (τ : K ≃+* K) (u : K) : rep K (longWord τ u) = long τ u := by
  apply LinearEquiv.ext
  intro v
  simp only [longWord, map_mul, mul_apply_eq_comp, positive0, positive3, long_apply]
  funext j
  cases j <;> simp only [shear, pos0, pos3] <;> ring

attribute [local simp] CharTwo.two_eq_zero three_one four_zero

set_option maxHeartbeats 1000000 in
theorem image_short (hτ : Twist τ) (a b : K) : rep K (shortWord τ a b) = swift hτ a b := by
  apply LinearEquiv.ext
  intro v
  simp only [shortWord, map_mul, mul_apply_eq_comp, positive1, positive2, weyl1,
    weyl2, weyl1_inv, weyl2_inv, swift_apply]
  funext j
  cases j <;>
    simp only [pos1, pos2, w1, w2, shortMap, CharTwo.add_sq] <;>
    ring_nf <;> simp

variable [Finite K]

theorem sigma_eq (a : ℕ) (x : K) :
    largeReeSigma a x = iterateFrobeniusEquiv K 2 (a+1) x := by
  rw [largeReeSigma, iterateFrobeniusEquiv_def, pow_succ']

theorem shortWord_val {a : ℕ} (h : Twist (iterateFrobeniusEquiv K 2 (a+1))) (u b : K) :
    (shortWord (iterateFrobeniusEquiv K 2 (a+1)) u b).val =
    largeReeCoord a K u (b + u * iterateFrobeniusEquiv K 2 (a+1) u) := by
  rw [largeReeCoord, largeReeP, sigma_eq, sigma_eq, map_add, map_mul, h u,
    mul_comm _ (u ^ 2), add_assoc, CharTwo.add_self_eq_zero, add_zero, pin0, pin1, pin2, pin3]
  rfl

end Large

end GI.Equivalence.Ree
