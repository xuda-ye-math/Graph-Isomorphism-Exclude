module

public import Isomorphism.LogSquared.Top.Install
public import Isomorphism.LogSquared.InternalService
public import GIReduce.Bound.LogSquared.Central.Homogeneous

@[expose] public section

/-!
# The compact affine service used before top projection
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open scoped GI.LogSquared.Positions.Mixed.Chart

def firstA (k f : ℕ) := Central.Survey.costA k f (expenseA k f scalarCoefficient tracePower)
def firstB (k f : ℕ) := Central.Survey.costB k f (expenseB k f scalarCoefficient tracePower)

def smallA (k f : ℕ) := Affine.leafA k f (firstA k f)
def smallB (k f : ℕ) := Affine.leafB k f (firstB k f)

variable (main : GI.CFSG) (covers : CoverFacts) (polar : PolarFacts) (B : Cyclic.Block)

def compact (d k : ℕ) : Affine.Irreducible d k :=
  Affine.leaves main B (Central.Survey.ordinary main (Native.service main covers polar B d k 1) B)

theorem compact_priced (d k : ℕ) :
    Affine.Priced (compact main covers polar B d k) (smallA k B.fee) (smallB k B.fee) :=
  let Q := Native.service main covers polar B d k 1
  let L := Central.Survey.ordinary main Q B
  have h : Affine.Rate L (firstA k B.fee) (firstB k B.fee) :=
    Central.Survey.ordinary_rate main Q B
  Affine.priced main B L h


end GI.LogSquared.Wide.Top
end
