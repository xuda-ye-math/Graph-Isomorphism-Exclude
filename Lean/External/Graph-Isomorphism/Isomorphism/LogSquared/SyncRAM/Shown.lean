module

public import Isomorphism.LogSquared.SyncRAM.Merged

@[expose] public section

/-! # The charge and paired input are visible at the synchronized site -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Joint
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
open VectorEntry
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

open ShortBoards
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {main : GI.CFSG} {x : α → Host e} {u : ∀ i, Choice (x i) main}

structure Running (Γ : Formula.Context α) {x : α → Host e}
    (u : ∀ i, Choice (x i) main) : Prop where
  data : Host.Shown Γ x
  given : Given Γ (fun i => (u i).x)

namespace Running
variable (h : Running Γ u)
include h

theorem reindex (f : β → α) : Running (Γ.reindex f) (fun i => u (f i)) :=
  ⟨h.data.reindex f,h.given.reindex f⟩

theorem doubled : Jobs.AttachRAM.Pairing.Input Γ (fun i => (u i).double) := ⟨h.given⟩

theorem display : Control Γ (fun i => (u i).view) :=
  ShortBoards.controlled h.given (fun i => (u i).hs)

theorem same : Num Γ (fun i => bit ((u i).same = true)) :=
  h.display.jointCommon (fun i => (u i).y.U) (fun i => (u i).y.top)

theorem panels (ok : ∀ i, (u i).same = true) :
    GI.RAM.Quartic.Focus.PairData Γ (fun i => (u i).draw (ok i)) :=
  Read.joint h.display (fun i => (u i).y.U) (fun i => (u i).y.top) ok h.data.degree

end Running

end GI.LogSquared.Wide.Wire.Payload.Joint
end
