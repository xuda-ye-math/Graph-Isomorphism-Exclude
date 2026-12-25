module

public import Isomorphism.LogSquared.MarkedRAM.Combined

@[expose] public section

/-! # Identifying the normalized chart request in the local log -/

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


open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Vector.Affine (Principal)
open TowerPlay

open GI.Quartic.Large.Linear

set_option maxHeartbeats 700000 in
theorem match_slips (u : MarkedChart.Source) (c : u.ChartAnswer) :
    u.ask.toList.flatMap (fun t => slip u.s.q u.w u.mark u.s.x.m t c) = u.lastLog c := by
  unfold MarkedChart.Source.lastLog
  cases u.ask with
  | none => rfl
  | some a => rfl

end GI.LogSquared.Wide.Wire.LinearPlay
end
