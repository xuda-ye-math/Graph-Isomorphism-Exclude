module

public import Isomorphism.LogSquared.PanelRAM.Offer

@[expose] public section

/-! # Replay the recursive or external child before filtering -/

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

open GI.Quartic.OrdinaryRAM
open GI.Quartic.Large.Linear.Engine
open Jobs.ChartRAM.Callback
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]


namespace Frame
variable {x : α → FrameJob} (h : Presentation Γ x)
include h

theorem relay (sc : Num Γ (fun i => (Scales.mk (x i).d).P))
    (l : α → Script) (z : ∀ i, GI.Tables.Answer (x i).H)
    (ans : ∀ i, Answers (x i) (l i) (z i)) :
    Plays Γ l (fun i => GI.RAM.ShortRead.Pullback.reply (x i).H.subtype (z i)) := by
  choose a desc he using ans
  have hw := Payload.resume (fun i => stage (x i)) h.degree sc h.measure (visible h) a l desc
  apply Plays.finish hw
  intro β f recv
  apply (returnWord (h.reindex f) (fun i => a (f i)) recv).congr
  intro i
  exact congrArg (GI.RAM.ShortRead.Pullback.reply (x (f i)).H.subtype) (he (f i)).symm

end Frame

end GI.LogSquared.Wide.Wire.Payload.Panel
end
