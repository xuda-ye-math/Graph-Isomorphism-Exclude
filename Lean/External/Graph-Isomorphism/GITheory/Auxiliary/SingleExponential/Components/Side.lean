module

public import GITheory.Auxiliary.SingleExponential.Components.System

@[expose] public section

/-!
# Retaining physical matrices when one coefficient algebra shrinks

A side restriction can preserve every permutation. The source and
target conditions retain the matrices separately. The target shift is
removed on the right of either physical matrix, hence changes the two
sides of the target vector in opposite orders.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]

structure Side (P : Family F G W) (src tgt : G → Wˣ → Prop) where
  next : Family F G W
  lt : next.coeff < P.coeff
  restrict : ∀ g p, next.allows g p → P.allows g p
  shift : Wˣ
  one : P.allows 1 shift
  source : ∀ g p, src g p → next.allows g p
  target : ∀ g p, tgt g p → next.allows g (p * shift⁻¹)

abbrev Right (P R : Family F G W) (x y : W) :=
  Side P (onRight P R x x) (onRight P R x y)

abbrev Left (P R : Family F G W) (x y : W) :=
  Side R (onLeft P R x x) (onLeft P R x y)

namespace Side

variable {P R : Family F G W} {x y : W}

theorem right_source (d : Right P R x y) (g : G) (p r : Wˣ) :
    Pass d.next R x x g p r ↔ Pass P R x x g p r :=
  ⟨fun h => ⟨d.restrict g p h.right,h.left,h.eq⟩,
    fun h => ⟨d.source g p ⟨r,h⟩,h.left,h.eq⟩⟩

theorem left_source (d : Left P R x y) (g : G) (p r : Wˣ) :
    Pass P d.next x x g p r ↔ Pass P R x x g p r :=
  ⟨fun h => ⟨h.right,d.restrict g r h.left,h.eq⟩,
    fun h => ⟨h.right,d.source g r ⟨p,h⟩,h.eq⟩⟩

variable [Finite W]

theorem right_pass (d : Right P R x y) (g : G) (p r : Wˣ) :
    Pass d.next R x (y*(d.shift⁻¹).val) g p r ↔ Pass P R x y g (p*d.shift) r := by
  constructor
  · intro h
    refine ⟨(P.right d.one).mpr (d.restrict _ _ h.right),h.left,?_⟩
    rw [Units.val_mul,← mul_assoc,h.eq,mul_assoc,mul_assoc,Units.inv_mul,mul_one]
  · intro h
    have e := d.target g _ ⟨r,h⟩
    rw [mul_inv_cancel_right] at e
    refine ⟨e,h.left,?_⟩
    rw [← mul_assoc,← h.eq,Units.val_mul,mul_assoc,mul_assoc,Units.mul_inv,mul_one]

theorem left_pass (d : Left P R x y) (g : G) (p r : Wˣ) :
    Pass P d.next x (d.shift.val*y) g p r ↔ Pass P R x y g p (r*d.shift) := by
  constructor
  · intro h
    exact ⟨h.right,(R.right d.one).mpr (d.restrict _ _ h.left),
      h.eq.trans (mul_assoc r.val d.shift.val y).symm⟩
  · intro h
    have e := d.target g _ ⟨p,h⟩
    rw [mul_inv_cancel_right] at e
    exact ⟨h.right,e,h.eq.trans (mul_assoc r.val d.shift.val y)⟩

theorem right_exact (d : Right P R x y) :
    solutions d.next R x (y*(d.shift⁻¹).val) = solutions P R x y := by
  ext g
  constructor
  · rintro ⟨p,r,h⟩
    exact ⟨_,_,(d.right_pass g p r).mp h⟩
  · rintro ⟨p,r,h⟩
    exact ⟨p*d.shift⁻¹,r,(d.right_pass _ _ _).mpr (by rwa [inv_mul_cancel_right])⟩

theorem left_exact (d : Left P R x y) :
    solutions P d.next x (d.shift.val*y) = solutions P R x y := by
  ext g
  constructor
  · rintro ⟨p,r,h⟩
    exact ⟨_,_,(d.left_pass g p r).mp h⟩
  · rintro ⟨p,r,h⟩
    exact ⟨p,r*d.shift⁻¹,(d.left_pass _ _ _).mpr (by rwa [inv_mul_cancel_right])⟩

end Side
end GI.Auxiliary.SingleExponential.Components
