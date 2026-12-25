module

public import Isomorphism.LogSquared.PanelRAM.Shown

@[expose] public section

/-! # Run the inverse-offset comparison and recover the full cover answer -/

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

namespace Running
variable (h : Running Γ z)
include h
variable (hs : ∀ i, (z i).y.C.selected = true)

theorem active (ok : ∀ i, (z i).same (hs i) = true) :
    Plays Γ (fun i => (x i).port.log ((z i).chosen (hs i)).body)
      (fun i => GI.RAM.ShortRead.Pullback.reply (z i).y.setting.X.cover
        ((x i).port.output ((z i).chosen (hs i)).body)) := by
  choose r he using fun i => (z i).paired (hs i) (ok i)
  have hw := Trial.play r (fun i => (z i).offset (hs i))
    (fun i => (z i).decode (hs i) (ok i)) (fun i => (z i).y.setting.X.cover)
    (h.panels hs ok) (Read.shift (h.display hs)) h.data.tables (fun i => (x i).valid)
  refine Plays.congr (hw ?_) (fun i => congrArg _ (he i).symm) ?_
  · intro β f a recv
    exact Read.result ((h.display hs).reindex f)
      (fun i => (z (f i)).y.U) (fun i => (z (f i)).y.top)
      (fun i => (z (f i)).y.M) (fun i => (z (f i)).y.setting.computed)
      (fun i => ok (f i)) (h.data.degree.reindex f) a recv
  intro i
  rw [he i]
  rfl

end Running

end GI.LogSquared.Wide.Wire.Payload.Panel
end
