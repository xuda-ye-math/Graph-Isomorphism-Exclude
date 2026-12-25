module

public import Isomorphism.LogSquared.EntryRAM.Screens
public import Isomorphism.LogSquared.PayloadRAM.Solver

@[expose] public section

/-! # The exact subframe service selected by the simultaneous network -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LinearPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.LogSquared.Wide.Principal (Schedule)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track
open LivePlay
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track CompactPlay

variable (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (B : Cyclic.Block)
    (r : GI.Tables.Rates) (A D : Monomial) (a b : ℕ)

variable (P : Projections (Top.policy A D) CompactPlay.width) (f : Responses) (e : ℕ)
local notation "net" => networks main cov pol B r A D a b

open VectorEntry.Carrier Payload
set_option maxHeartbeats 1800000
set_option maxRecDepth 12500
set_option exponentiation.threshold 4096
variable (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
local notation "N" => netAt (networks main cov pol B r A D a b) x h
local notation "T" => networkTree N h
local notation "E" => carrier main cov pol B r A D a b x h
local notation "cost" => Cost.workFee x.j b
local notation "spaceAt" => Early.ready x.F A D breadth le_rfl
local notation "tableAt" => Hierarchy.atOrigin cost main CompactPlay.order r x.hd (pay b x)
local notation "baseAt" => hosting main cov pol B r A D a b P f e hf x h

open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs.VectorRAM


open RelativeEntry

def selectedDoor (v : Motion.Leaf baseAt) :
    Door (endAt main cov pol B r A D a b P f e hf x h v) r where
  gateway := TerminalEntry.gateway (A := v.v.problem) (C := v.core.1)
    (t := Early.sources Top.depth CompactPlay.width) v.core.2 main
    v.v.reached v.v.bounded (TerminalEntry.adequate widthTable) A D breadth le_rfl
  envelope := TerminalEntry.envelope v.v.bounded (TerminalEntry.adequate widthTable)
    x.F A D breadth le_rfl
  large := CompactPlay.order
  work := Cost.workFee x.j (Hierarchy.exponent r CompactPlay.width (budget b))
  calls := Cost.limit x.j (Hierarchy.exponent r CompactPlay.width 0)
  hw := (Hierarchy.priced cost r (pay b x) CompactPlay.width).1
  hq := (Hierarchy.priced cost r (pay b x) CompactPlay.width).2

def selectedBasis (v : Motion.Leaf baseAt) :
    RelativeEntry.Basis (endAt main cov pol B r A D a b P f e hf x h v) r where
  p := selectedDoor main cov pol B r A D a b P f e hf x h v
  limit := TerminalEntry.width_fit widthProjection
  room := Top.RelativeLeaf.packet x.j widthLeaf
  grid := TerminalEntry.table_bound widthTable
  covers := cov
  polar := pol
  work := Cost.workFee x.j (Top.RelativeLeaf.workRate Top.depth r CompactPlay.width (budget b))
  calls := Cost.limit x.j (Top.RelativeLeaf.callRate Top.depth r CompactPlay.width)
  hw := Top.RelativeLeaf.priced Top.depth r CompactPlay.width (pay b x)
  hq := (Top.RelativeLeaf.counted x.j Top.depth r CompactPlay.width).le

theorem selected_ok : Allows main cov pol B r A D a b P f e hf
    (RelativeEntry.accepted main r CompactPlay.width) := by
  intro x h v _
  refine ⟨rfl,rfl,selectedBasis main cov pol B r A D a b P f e hf x h v,?_⟩
  intro node hs
  rfl

end GI.LogSquared.Wide.Wire.LinearPlay
end
