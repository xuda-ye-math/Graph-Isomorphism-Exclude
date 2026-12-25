module

public import Isomorphism.LogSquared.RecoveryRAM.Connected

@[expose] public section

/-! # Replaying both stages of recovery and the full projected computation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

namespace Linked
variable {z : α → ProjectedPlay.Route} {a : ∀ i, Link (z i)} (h : Linked Γ z a)
include h

variable (render : Renders)
include render

theorem known : Known Γ (fun i => (a i).board) where
  data := h.data
  last := h.last
  valid := h.valid
  tables := h.tables
  layout := h.outerLayout
  seen := h.outerSeen
  pairs := fun e inc q hs ht => (h.machine.pull e inc).play q hs ht render

end Linked

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
