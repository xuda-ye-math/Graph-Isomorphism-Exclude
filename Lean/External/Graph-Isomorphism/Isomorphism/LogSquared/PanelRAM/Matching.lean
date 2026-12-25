module

public import Isomorphism.LogSquared.PanelRAM.Duel

@[expose] public section

/-! # Complete the chart comparison, including the unequal-top branch -/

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

theorem compared :
    Plays Γ (fun i => (x i).port.log ((z i).chosen (hs i)).body)
      (fun i => GI.RAM.ShortRead.Pullback.reply (z i).y.setting.X.cover
        ((x i).port.output ((z i).chosen (hs i)).body)) := by
  apply Plays.cases (h.same hs)
  · exact (h.reindex Subtype.val).active (fun i => hs i.val) (fun i => i.property)
  refine (Plays.done (Word.bit _ false)).congr ?_ ?_
  · intro i
    rw [(z i.val).failed (hs i.val) i.property]
    rfl
  intro i
  rw [(z i.val).failed (hs i.val) i.property]
  rfl

include hs in
theorem matching (s : ∀ i, (z i).Schedule) :
    Plays Γ (fun i => (s i).events (.matching (z i).y.first))
      (fun i => GI.RAM.ShortRead.Pullback.reply (z i).y.H.subtype
        ((z i).value (.matching (z i).y.first))) := by
  apply (h.compared hs).congr
  · intro i
    rw [(s i).matching,(z i).match_body (h.aligned i) (hs i)]
    rfl
  intro i
  unfold Visit.value
  rw [(z i).match_body (h.aligned i) (hs i)]
  exact congrArg (fun f : (z i).y.H →* Perm (z i).y.n =>
    GI.RAM.ShortRead.Pullback.reply f (((z i).chosen (hs i)).body.run (x i).f))
    (z i).y.setting.action

end Running

end GI.LogSquared.Wide.Wire.Payload.Panel
end
