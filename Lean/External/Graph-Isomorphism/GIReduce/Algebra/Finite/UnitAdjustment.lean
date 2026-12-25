module

public import GIReduce.Algebra.Finite.RegularUnit
public import GIReduce.Algebra.Finite.Conjugacy

@[expose] public section

/-!
# Explicit stable-range-one correction

For an inner inverse y of a which is itself a unit with inverse x, set
z=(1-ay)x. The product (a+(1-ab)z)y differs from one by a square-zero
element. It suffices to compute z modulo the Jacobson radical, lift it
and apply the correction in the original algebra.
-/

namespace GI.FiniteAlgebra

open Module

variable {F B : Type*} [Field F] [Ring B] [Algebra F B]

variable [DecidableEq F] (c : Coordinates F B)

section Semisimple

variable [DecidableEq B]

def regularAdjustment (a : B) : B :=
  let v := Cut.regularPair c a
  (1-a*v.2)*v.1

theorem regularAdjustment_correct [Module.Finite F B] [IsSemisimpleRing B] (a b : B) :
    IsUnit (corrected a b (regularAdjustment c a)) := by
  obtain ⟨h₁,h₂,h₃⟩ := Cut.regularPair_correct c a
  exact corrected_unit _ _ _ _ h₂ h₁ h₃

end Semisimple

noncomputable section

variable [DecidableEq B] (xs : List B)
  (hs : rowSpan F xs = (Ring.jacobson B).restrictScalars F)

def liftAdjustment (a : B) : B :=
  let := (c.representatives_injective xs hs).decidableEq
  let π := Ideal.Quotient.mk (Ring.jacobson B)
  c.representatives xs hs (regularAdjustment (c.quotient xs hs) (π a))

theorem liftAdjustment_correct [Module.Finite F B] (a b : B) :
    IsUnit (corrected a b (liftAdjustment c xs hs a)) := by
  let := IsArtinianRing.of_finite F B
  let := (c.representatives_injective xs hs).decidableEq
  apply unit_of_residue F
  rw [liftAdjustment, corrected, map_add, map_mul, map_sub, map_one, map_mul]
  rw [c.representatives_right xs hs]
  exact regularAdjustment_correct _ _ _

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [Algebra (ZMod p) B]
    [IsScalarTower (ZMod p) F B] {k n : ℕ}
    (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F B)

def unitAdjustment (x : B) : B :=
  liftAdjustment (Coordinates.fromBasis b) (Radical.radicalBasis d b)
    (Radical.radicalBasis_correct d b).2.2 x

theorem unitAdjustment_correct (x y : B) : IsUnit (corrected x y (unitAdjustment d b x)) := by
  let : Module.Finite F B := Module.Finite.of_basis b
  exact liftAdjustment_correct _ _ _ x y

end
end GI.FiniteAlgebra
