module

public import Isomorphism.LogSquared.PayloadRAM.Parts
public import Isomorphism.LogSquared.VectorRAM.Recursive
public import Isomorphism.LogSquared.VectorRAM.Ready

@[expose] public section

/-! # The precise affine leaf used by the simultaneous network -/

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

open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs.VectorRAM

theorem widthTable : TerminalEntry.tablePower Top.depth ≤ CompactPlay.width := by
  unfold CompactPlay.width CompactPlay.depth Top.span
  omega

theorem widthLeaf : Top.RelativeLeaf.required Top.depth ≤ CompactPlay.width := by
  unfold CompactPlay.width CompactPlay.depth Top.span
  omega

theorem widthProjection : TerminalEntry.widthPower Top.depth ≤ CompactPlay.width := by
  unfold CompactPlay.width CompactPlay.depth Top.span
  omega

abbrev endAt (v : Motion.Leaf baseAt) : WideEnd.Scene Top.depth := ⟨baseAt,v⟩

abbrev selectedWork := Cost.workFee x.j (Equations.topWork r CompactPlay.width (budget b)
    (Top.RelativeLeaf.workRate Top.depth r CompactPlay.width (budget b)))
abbrev selectedCalls := Cost.limit x.j (Equations.topCalls r CompactPlay.width
    (Top.RelativeLeaf.callRate Top.depth r CompactPlay.width))

set_option exponentiation.threshold 4096 in
def selectedSimple (v : VectorEntry.Child x.F Top.depth)
    (s : Jobs.VectorRAM.Core.Result (pairQuery v)) :
    TerminalEntry.SimpleAt x.F (Top.policy A D) CompactPlay.width
      (Early.sources Top.depth CompactPlay.width) (VectorEntry.size x.j Top.depth)
      (selectedWork r b x) (selectedCalls r x) v.frame v.problem.denote :=
  Top.RelativeLeaf.simple (A := v.problem) (C := s.1) (u := Early.sources Top.depth CompactPlay.width)
    s.2 main v.reached v.bounded A D breadth le_rfl CompactPlay.order r x.hd
    (pay b x) widthTable widthLeaf widthProjection cov pol 0

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 11000 in
set_option maxHeartbeats 1500000 in
def nodeSolver (v : Motion.Leaf baseAt) :
    Motion.Solver (endAt main cov pol B r A D a b P f e hf x h v) where
  work := selectedWork r b x
  calls := selectedCalls r x
  simple := by
    change TerminalEntry.SimpleAt x.F (Top.policy A D) CompactPlay.width
      (Early.sources Top.depth CompactPlay.width) (VectorEntry.size x.j Top.depth)
      (selectedWork r b x) (selectedCalls r x) v.v.frame v.v.problem.denote
    exact selectedSimple main cov pol r A D b x v.v v.core

def Allows (C : Motion.Satisfies Top.depth) : Prop :=
  ∀ (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
    (v : Motion.Leaf (hosting main cov pol B r A D a b P f e hf x h)),
    Motion.reps (hosting main cov pol B r A D a b P f e hf x h) v.v v.core = [] →
      C _ (nodeSolver main cov pol B r A D a b P f e hf x h v)

end GI.LogSquared.Wide.Wire.LinearPlay
end
