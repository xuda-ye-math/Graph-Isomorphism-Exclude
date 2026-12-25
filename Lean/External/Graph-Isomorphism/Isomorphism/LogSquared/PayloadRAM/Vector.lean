module

public import Isomorphism.LogSquared.PayloadRAM.Large
public import Isomorphism.LogSquared.VectorRAM.Handle
public import Isomorphism.LogSquared.PayloadRAM.Panel
public import Isomorphism.LogSquared.PayloadRAM.Attachment

@[expose] public section

/-! # All auxiliary actions reduce to the affine leaf implementation -/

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

set_option exponentiation.threshold 32768 in
set_option maxRecDepth 11000 in
set_option maxHeartbeats 2000000 in
theorem vector {C : Motion.Satisfies Top.depth}
    (screen : Motion.Screens C)
    (w : Allows main cov pol B r A D a b P f e hf C) :
    Handles main cov pol B r A D a b P f e hf .vector
      (Motion.rule (Motion.threshold (Motion.decline C))) := by
  refine ⟨Motion.reads main (Motion.shows (Motion.down screen)),?_⟩
  intro x h z hz hk
  have ready : Motion.Installed (h := (hosting main cov pol B r A D a b P f e hf x h)) (stopAt main cov pol B r A D a b x)
      (Motion.threshold (Motion.decline C)) :=
    Motion.charged (h := (hosting main cov pol B r A D a b P f e hf x h)) (work := inside r b x)
      (calls := Cost.limit x.j (CompactPlay.calls r)) (budget := Cost.workFee x.j (steps r a b B.fee))
      (longExit main cov pol r A D b x)
      (largePaid B r a b x) (forSolver main cov pol B r A D a b P f e hf x h w)
  dsimp only [netAt,networks,Top.allFrames,Top.search,Top.threshold,Top.synchronized,
    Top.recursive,Top.matched,Top.staged,Top.assemble]
  apply Motion.handle main (h := (hosting main cov pol B r A D a b P f e hf x h)) (a := a) (b := steps r a b B.fee)
    (m := CompactPlay.calls r) (Top.selector x.F main r Top.depth CompactPlay.width a 0 B.fee
      (fee := Cost.workFee x.j b) (b := b) le_rfl)
    (stopAt main cov pol B r A D a b x) ready
  · constructor <;> intros <;> rfl
  · exact hz
  · exact hk

theorem bundle {C : Motion.Satisfies Top.depth}
    (screen : Motion.Screens C)
    (w : Allows main cov pol B r A D a b P f e hf C) :
    Payloads main cov pol B r A D a b P f e :=
  parts main cov pol B r A D a b P f e hf
    (vector main cov pol B r A D a b P f e hf screen w)
    (panel main cov pol B r A D a b P f e hf)
    (attachment main cov pol B r A D a b P f e hf)

end GI.LogSquared.Wide.Wire.LinearPlay
end
