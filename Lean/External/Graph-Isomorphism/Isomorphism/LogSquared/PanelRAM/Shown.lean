module

public import Isomorphism.LogSquared.PayloadRAM.Channels
public import Isomorphism.LogSquared.PanelRAM.Comparison

@[expose] public section

/-! # The charged layer controls the canonical pair on each selected chart -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Panel
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000

open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover GI.Service GI.Height
open GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.ShortRead.Pullback
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

open ShortBoards
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]


variable {main : GI.CFSG} {x : α → Host e} {z : ∀ i, Visit (x i) main}

structure Running (Γ : Formula.Context α) {x : α → Host e} (z : ∀ i, Visit (x i) main) : Prop where
  data : Host.Shown Γ x
  given : Given Γ (fun i => (z i).y.setting)
  aligned : ∀ i, (z i).Aligned

namespace Running
variable (h : Running Γ z)
include h

theorem reindex (f : β → α) : Running (Γ.reindex f) (fun i => z (f i)) :=
  ⟨h.data.reindex f,h.given.reindex f,fun i => h.aligned (f i)⟩

variable (hs : ∀ i, (z i).y.C.selected = true)

theorem display : Control Γ (fun i => (z i).view (hs i)) :=
  ShortBoards.controlled h.given hs

theorem same : Num Γ (fun i => bit ((z i).same (hs i) = true)) :=
  (h.display hs).sameTop (fun i => (z i).y.U) (fun i => (z i).y.top)
    (fun i => (z i).y.M) (fun i => (z i).y.setting.computed)

theorem panels (ok : ∀ i, (z i).same (hs i) = true) :
    GI.RAM.Quartic.Focus.PairData Γ (fun i => (z i).draw (hs i) (ok i)) :=
  Read.pair (h.display hs) (fun i => (z i).y.U) (fun i => (z i).y.top)
    (fun i => (z i).y.M) (fun i => (z i).y.setting.computed) ok h.data.degree

end Running

end GI.LogSquared.Wide.Wire.Payload.Panel
end
