module

public import Isomorphism.LogSquared.PayloadRAM.Solver

@[expose] public section

/-! # The semantic large exit is the selected affine solver -/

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
set_option maxHeartbeats 840000
set_option maxRecDepth 3200
variable (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
local notation "N" => netAt (networks main cov pol B r A D a b) x h
local notation "T" => networkTree N h
local notation "E" => carrier main cov pol B r A D a b x h
local notation "cost" => Cost.workFee x.j b
local notation "spaceAt" => Early.ready x.F A D breadth le_rfl
local notation "tableAt" => Hierarchy.atOrigin cost main CompactPlay.order r x.hd (pay b x)
local notation "baseAt" => hosting main cov pol B r A D a b P f e hf x h

open GI.Quartic.Large.Linear
open Top.RelativeLeaf

theorem shortCap :
    fullCalls Top.depth r CompactPlay.width ≤ CompactPlay.calls r :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

theorem largeCap :
    totalWork Top.depth r CompactPlay.width (budget b) ≤ steps r a b B.fee :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

abbrev inside :=
  Cost.workFee x.j (fullWork Top.depth r CompactPlay.width (budget b))

def longExit :
    TerminalEntry.Large x.F Top.depth (Top.policy A D) CompactPlay.width
      (Early.sources Top.depth CompactPlay.width) (inside r b x) (Cost.limit x.j (CompactPlay.calls r)) := by
  intro p i q v _ U _ _ Y M G S hn src _ path _ y
  let Z := Top.RelativeLeaf.solved S main path hn A D breadth le_rfl CompactPlay.order r
    x.hd (pay b x) widthTable widthLeaf widthProjection cov pol 0 src y
  exact ⟨Z.body,Z.valid,Z.localCost,fun f => (Z.requests f).trans (Equations.at_limit x.j (shortCap r))⟩

theorem largePaid :
    (VectorEntry.size x.j Top.depth)^32768 + inside r b x ≤ Cost.workFee x.j (steps r a b B.fee) :=
  (total_priced x.j Top.depth r CompactPlay.width (budget b)).trans
    (Cost.embed (largeCap B r a b) (largeCap B r a b))

abbrev stopAt : VectorEntry.TerminalService x.F Top.depth (Top.policy A D)
    CompactPlay.width (Early.sources Top.depth CompactPlay.width)
    (Cost.workFee x.j (steps r a b B.fee)) (Cost.limit x.j (CompactPlay.calls r)) :=
  TerminalEntry.install (longExit main cov pol r A D b x) (largePaid B r a b x)

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem forSolver {C : Motion.Satisfies Top.depth}
    (w : Allows main cov pol B r A D a b P f e hf C) :
    Motion.PaidLarge (h := baseAt) (longExit main cov pol r A D b x) (Motion.decline C) := by
  intro v hz
  exact ⟨v.ordered,v.chosen,nodeSolver main cov pol B r A D a b P f e hf x h v,
    w x h v hz,rfl,rfl⟩

end GI.LogSquared.Wide.Wire.LinearPlay
end
