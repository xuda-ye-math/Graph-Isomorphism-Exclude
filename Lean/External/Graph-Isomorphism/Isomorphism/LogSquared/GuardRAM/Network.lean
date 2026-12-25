module

public import Isomorphism.LogSquared.GuardRAM.Install
public import Isomorphism.LogSquared.GuardRAM.SelectedJobs
public import Isomorphism.LogSquared.GuardRAM.Synced
public import Isomorphism.LogSquared.LinearRAM.Tagged

@[expose] public section

/-! # The concrete recursive network only visits admissible successors -/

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


variable (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
local notation "N" => netAt (networks main cov pol B r A D a b) x h
abbrev allowed : (N).X.Job → Prop := VectorEntry.eligible x.F depth x.hd

set_option maxHeartbeats 760000 in
theorem admissible_step (q : (N).X.Job)
    (go : Track.Respond x.F depth (N).X (Top.policy A D) CompactPlay.width
      (Early.sources depth CompactPlay.width) (.inr q))
    (hq : allowed main cov pol B r A D a b x h q) :
    VectorEntry.closed ((N).extra q go) := by
  dsimp only [netAt,networks,Top.allFrames,Top.search,Top.threshold,Top.synchronized,
    Top.recursive,Top.matched,Top.staged,Top.assemble]
  apply Stages.safe_install
  · apply Wide.Selected.correct_install
    apply VectorEntry.kept_close
    apply Synchronized.clean_install
  exact hq

end GI.LogSquared.Wide.Wire.LinearPlay
end
