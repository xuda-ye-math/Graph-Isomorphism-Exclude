module

public import Isomorphism.LogSquared.RecoveryRAM.Desk

@[expose] public section

/-! # Replaying the computation from a packet and its root context -/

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

theorem Desk.play {p : α → Sweep.Port} (h : Desk Γ p) (render : Renders)
    (main : GI.CFSG) (side : Side) (e : ℕ)
    {w v : α → Bits} {s : α → Script} (hw : Word Γ w)
    (ok : ∀ i, Receipt main side e (p i) (w i) (s i) (v i)) : Plays Γ s v := by
  choose z a hp he ready packed log reply using ok
  have k := h.start e z hp he (hw.congr (fun i => (packed i).symm))
  exact ((k.linked side a ready).solve render main).congr log reply

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
