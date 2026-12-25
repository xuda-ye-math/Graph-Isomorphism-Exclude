module

public import GITheory.Auxiliary.Residue.Images

@[expose] public section

/-!
# Closure and division of lifted labels
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open GI.Auxiliary.Projection

namespace Family

variable (E : Family F G M)

variable {g h : G} {x y : Mˣ}

theorem times (hx : E.allows g x) (hy : E.allows h y) : E.allows (g*h) (x*y) := by
  obtain ⟨a,ha,rfl⟩ := (E.iff_unit _ _).mp hx
  obtain ⟨b,hb,rfl⟩ := (E.iff_unit _ _).mp hy
  have ht : (E.lift g * b * (E.lift g)⁻¹).val ∈ E.coeff := (E.normal g).forward _ hb
  have hi : (a * (E.lift g * b * (E.lift g)⁻¹) *
      (E.lift g * E.lift h * (E.lift (g*h))⁻¹)).val ∈ E.coeff :=
    E.coeff.mul_mem (E.coeff.mul_mem ha ht) (E.factor g h)
  simpa only [allows,mul_assoc,inv_mul_cancel_left] using hi

variable [Finite M]

theorem one_iff (u : Mˣ) : E.allows 1 u ↔ u.val ∈ E.coeff := by
  constructor
  · intro h
    have h' : (u * (E.lift 1)⁻¹ * E.lift 1).val ∈ E.coeff := E.coeff.mul_mem h E.one
    rwa [inv_mul_cancel_right] at h'
  · exact fun h => E.coeff.mul_mem h (inverse_mem E.coeff E.one)

theorem identity : E.allows 1 1 := (E.one_iff 1).mpr E.coeff.one_mem

theorem inverse (hx : E.allows g x) : E.allows g⁻¹ x⁻¹ := by
  have hh := E.times (E.base g⁻¹) hx
  rw [inv_mul_cancel,E.one_iff] at hh
  rw [allows,← mul_inv_rev]
  exact inverse_mem E.coeff hh

theorem right (hy : E.allows 1 y) : E.allows g (x*y) ↔ E.allows g x := by
  constructor
  · intro h
    have e := E.times h (E.inverse hy)
    rwa [inv_one,mul_one,mul_inv_cancel_right] at e
  · intro h
    simpa only [mul_one] using E.times h hy

theorem left (hy : E.allows 1 y) : E.allows g (y*x) ↔ E.allows g x := by
  constructor
  · intro h
    have e := E.times (E.inverse hy) h
    rwa [inv_one,one_mul,inv_mul_cancel_left] at e
  · intro h
    simpa only [one_mul] using E.times hy h

theorem quotient (hx : E.allows g x) (hy : E.allows g y) :
    (x*y⁻¹).val ∈ E.coeff ∧ (x⁻¹*y).val ∈ E.coeff := by
  exact ⟨by simpa only [mul_inv_cancel,E.one_iff] using E.times hx (E.inverse hy),
    by simpa only [inv_mul_cancel,E.one_iff] using E.times (E.inverse hx) hy⟩

end Family

end GI.Auxiliary.Residue
