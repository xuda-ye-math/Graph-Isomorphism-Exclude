module

public import GITheory.Auxiliary.SingleExponential.Components.Fixed

@[expose] public section

/-!
# Replacing a section by evaluated lifts

A section may change by a different coefficient unit at each label.
Neither the allowed matrices nor the one-sided actions change.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Family

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    (P : Family F G W) (p : G → Wˣ) (hp : ∀ g, P.allows g (p g))

def refresh : Family F G W where
  coeff := P.coeff
  lift := p
  normal g := P.normalizes (hp g)
  one := (P.one_iff _).mp (hp 1)
  factor g h := (P.quotient (P.times (hp g) (hp h)) (hp _)).1

theorem refresh_iff (g : G) (u : Wˣ) : (P.refresh p hp).allows g u ↔ P.allows g u := by
  constructor
  · intro hu
    have e := (P.left (x := p g) (g := g) ((P.one_iff _).mpr hu)).mpr (hp g)
    change P.allows g (u * (p g)⁻¹ * p g) at e
    rwa [inv_mul_cancel_right] at e
  · intro hu
    exact (P.quotient hu (hp g)).1

end GI.Auxiliary.Residue.Family

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]

variable {P R : Family F G W} (p r : G → Wˣ)
    (hp : ∀ g, P.allows g (p g)) (hr : ∀ g, R.allows g (r g))

theorem refreshed (x y : W) :
    solutions (P.refresh p hp) (R.refresh r hr) x y = solutions P R x y := by
  ext g
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,(P.refresh_iff p hp g a).mp h.right,(R.refresh_iff r hr g b).mp h.left,h.eq⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,(P.refresh_iff p hp g a).mpr h.right,(R.refresh_iff r hr g b).mpr h.left,h.eq⟩

variable {V U L : Submodule F W}

theorem Invariant.refresh (h : Invariant P R V) :
    Invariant (P.refresh p hp) (R.refresh r hr) V :=
  ⟨h.right,h.left,fun g a b ha hb =>
    h.move g a b ((P.refresh_iff p hp _ _).mp ha) ((R.refresh_iff r hr _ _).mp hb)⟩

theorem Fixed.refresh (h : Fixed P R V U L) :
    Fixed (P.refresh p hp) (R.refresh r hr) V U L :=
  ⟨h.toInvariant.refresh p r hp hr,h.leU,h.leL,h.rightU,h.leftL,
    fun g a ha => h.liftU g a ((P.refresh_iff p hp _ _).mp ha),
    fun g b hb => h.liftL g b ((R.refresh_iff r hr _ _).mp hb),h.idealU,h.idealL⟩

end GI.Auxiliary.SingleExponential.Components
