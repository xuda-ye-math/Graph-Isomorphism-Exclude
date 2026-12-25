module

public import Isomorphism.LogSquared.LiveRAM.Programs

@[expose] public section

/-! # Reassembling the live legs with the network's own inclusions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track CompactPlay

variable (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (B : Cyclic.Block)
    (r : GI.Tables.Rates) (A D : Monomial) (a b : ℕ)
    (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
    (z : x.OrdinaryAt depth)
local notation "N" => netAt (networks main cov pol B r A D a b) x h
local notation "go" => ordinaryCalls N h z
local notation "fee" => Cost.workFee x.j b
local notation "vectors" => vectorsAt main cov pol B r A D a b x h z
local notation "seeds" => seedsAt main cov pol r A D b x z
local notation "pairs" => pairsAt main cov pol r A D b x z
local notation "mid" => Top.inner r depth CompactPlay.width (budget b)
local notation "bound" => CompactPlay.calls r

def activeAt : Equations.LocalCases z go x.hd 0 (Cost.workFee x.j mid) (Cost.limit x.j bound) :=
  Active.install main A D breadth le_rfl fee r CompactPlay.order (pay b x) allow
    Stages.marked le_rfl go (le_max_right _ _)
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    vectors
    (Top.installed main z A D breadth le_rfl fee r CompactPlay.order (pay b x) room
      x.hd cov pol le_rfl)

def bothAt : Equations.Both z go x.hd 0 (Cost.workFee x.j (pendingWork r b)) (Cost.limit x.j bound) :=
  Equations.both main z A D breadth le_rfl fee r CompactPlay.order (pay b x) allow go x.hd
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    (activeAt main cov pol B r A D a b x h z) pairs

set_option maxHeartbeats 800000 in
theorem exact_program :
    @continuation main cov pol B r A D a b x h z =
    @bothAt main cov pol B r A D a b x h z := by
  rfl

end GI.LogSquared.Wide.Wire.LivePlay
end
