module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

/-!
# Canonical commutator lifts

A section with central discrepancies gives a well-defined commutator.
The section need not preserve multiplication.
-/

namespace GI.Abelian.Letters

open scoped commutatorElement

structure Lift (H Q R : Type*) [Group H] [Group Q] [Ring R] where
  f : H →* Rˣ
  q : H →* Q
  rep : Q → H
  section_eq : ∀ x, q (rep x) = x
  central : ∀ h, q h = 1 → ∀ u, Commute (f h) (f u)

namespace Lift

variable {H Q R : Type*} [Group H] [Group Q] [Ring R] (L : Lift H Q R)

theorem replace_left {x x' : H} (h : L.q x = L.q x') (y : H) :
    ⁅L.f x,L.f y⁆ = ⁅L.f x',L.f y⁆ := by
  have he := (L.central (x'⁻¹ * x) (by rw [map_mul,map_inv,h,inv_mul_cancel]) y).eq
  rw [map_mul,map_inv] at he
  calc
    _ = L.f x' * ((L.f x'⁻¹ * L.f x) * L.f y) * (L.f x)⁻¹ * (L.f y)⁻¹ := by
      rw [commutatorElement_def,map_inv]; group
    _ = _ := by rw [map_inv,he,commutatorElement_def]; group

theorem replace_right {y y' : H} (h : L.q y = L.q y') (x : H) :
    ⁅L.f x,L.f y⁆ = ⁅L.f x,L.f y'⁆ := by
  have he := congrArg (fun a : Rˣ => a⁻¹) (L.replace_left h x)
  simpa only [commutatorElement_def,mul_inv_rev,inv_inv,mul_assoc] using he

def unit (x : Q) := L.f (L.rep x)

def pair (x y : Q) := ⁅L.unit x,L.unit y⁆

theorem pair_eq (x y : H) : L.pair (L.q x) (L.q y) = ⁅L.f x,L.f y⁆ := by
  rw [pair,unit,unit,L.replace_left (L.section_eq (L.q x)),L.replace_right (L.section_eq (L.q y))]

theorem conjugate (g : H) (x y : Q) :
    MulAut.conj (L.f g) (L.pair x y) =
      L.pair (MulAut.conj (L.q g) x) (MulAut.conj (L.q g) y) := by
  have h (z : Q) : MulAut.conj (L.q g) z = L.q (MulAut.conj g (L.rep z)) := by
    rw [MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv,L.section_eq]
  rw [h x,h y,L.pair_eq,pair,unit,unit,map_commutatorElement]
  simp only [MulAut.conj_apply,map_mul,map_inv]

theorem commutes {z x y : Q} (hx : Commute z x) (hy : Commute z y) :
    Commute (L.unit z) (L.pair x y) := by
  have h := L.conjugate (L.rep z) x y
  rw [L.section_eq,MulAut.conj_apply,MulAut.conj_apply,MulAut.conj_apply,hx.eq,hy.eq,
    mul_inv_cancel_right,mul_inv_cancel_right] at h
  exact mul_inv_eq_iff_eq_mul.mp h

end Lift
end GI.Abelian.Letters
