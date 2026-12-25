module

public import GITheory.Auxiliary.SingleExponential.Components.Test
public import Isomorphism.SingleExponential.Auxiliary.Components.Install
public import GIReduce.Auxiliary.SingleExponential.Rectangle.Images
public import GIReduce.Auxiliary.Projection.Specified
public import Isomorphism.SingleExponential.Auxiliary.Double.Base

@[expose] public section

/-!
# A single test with both physical witnesses

The prescribed movement is pulled through the destination before
solving the two commuting corrections. Return the actual matrices
including their movement factors. The left correction is inverted
when going back to the original comparison equation.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open GI.Auxiliary.SingleExponential.Components.Multipliers MulOpposite
open GI.Auxiliary.Projection

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] (q : Comparison p G X W)

abbrev reversed := q.bBasis.2.map (opLinearEquiv (ZMod p))
abbrev rightBasis := GI.Auxiliary.SingleExponential.Rectangle.rangeBasis
  (post q.P.coeff) q.aBasis.2 q.ambient.2
abbrev leftBasis := GI.Auxiliary.SingleExponential.Rectangle.rangeBasis
  (pre q.R.coeff) q.reversed q.ambient.2

abbrev Corrections := (right q.P.coeff)ˣ × (left q.R.coeff)ˣ

def correct (x y : W) : Option q.Corrections :=
  GI.Auxiliary.Projection.Side.specified (A := side q.P.coeff) (Base.prime p)
    q.ambient.2 q.rightBasis.2 q.leftBasis.2 x y 1

variable [Finite W] [DecidableEq G]

def pulled (y : W) (g : G) :=
  (q.evaluated q.R g).val * y * ((q.evaluated q.P g)⁻¹).val

def physicalPair (g : G) (v : q.Corrections) : Wˣ × Wˣ :=
  (rightValue q.P.coeff v.1 * q.evaluated q.P g,
    (leftValue q.R.coeff v.2)⁻¹ * q.evaluated q.R g)

def check (x y : W) (g : G) : Option (Wˣ × Wˣ) :=
  (q.correct x (q.pulled y g)).map (q.physicalPair g)

variable (x y : W) (g : G)

theorem check_iff : (q.check x y g).isSome ↔ g ∈ solutions q.P q.R x y := by
  rw [check,Option.isSome_map]
  exact (GI.Auxiliary.Projection.Side.specified_iff (A := side q.P.coeff) (Base.prime p)
    q.ambient.2 q.rightBasis.2 q.leftBasis.2 x (q.pulled y g) 1
    (commutes _ _)).trans (Multipliers.translated (q.allowed q.P g) (q.allowed q.R g))

theorem check_pass {u : Wˣ × Wˣ} (h : q.check x y g = some u) :
    Pass q.P q.R x y g u.1 u.2 := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  have e := GI.Auxiliary.Projection.Side.specified_some (A := side q.P.coeff)
    (Base.prime p) q.ambient.2 q.rightBasis.2 q.leftBasis.2 x (q.pulled y g) 1 hv
  exact Multipliers.witness (q.allowed q.P g) (q.allowed q.R g) e

end Comparison
end GI.RAM.Auxiliary.SingleExponential.Components
