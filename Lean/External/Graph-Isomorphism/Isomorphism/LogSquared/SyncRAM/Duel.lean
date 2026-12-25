module

public import Isomorphism.LogSquared.SyncRAM.Shown

@[expose] public section

/-! # Run the merged comparison and recover its answer in the original cover -/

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

namespace Running
variable (h : Running Γ u)
include h

theorem active (ok : ∀ i, (u i).same = true) :
    Plays Γ (fun i => (u i).front)
      (fun i => GI.RAM.ShortRead.Pullback.reply (u i).x.X.cover
        ((x i).port.output (u i).start.body)) := by
  choose r he using fun i => (u i).paired (ok i)
  have hw := ShortBoards.Trial.play r (fun i => (u i).offset)
    (fun i => (u i).decode (ok i)) (fun i => (u i).x.X.cover)
    (h.panels ok) (Read.shift h.display) h.data.tables (fun i => (x i).valid)
  refine Plays.congr (hw ?_) (fun i => congrArg _ (he i).symm) ?_
  · intro β f a recv
    exact Read.joint_result (h.display.reindex f)
      (fun i => (u (f i)).y.U) (fun i => (u (f i)).y.top)
      (fun i => ok (f i)) (h.data.degree.reindex f) a recv
  intro i
  rw [he i]
  rfl

theorem compared :
    Plays Γ (fun i => (u i).front)
      (fun i => GI.RAM.ShortRead.Pullback.reply (u i).x.X.cover
        ((x i).port.output (u i).start.body)) := by
  apply Plays.cases h.same
  · exact (h.reindex Subtype.val).active (fun i => i.property)
  refine (Plays.done (Word.bit _ false)).congr ?_ ?_
  · intro i
    unfold Choice.front
    rw [(u i.val).failed i.property]
    rfl
  intro i
  rw [(u i.val).failed i.property]
  rfl

theorem matching (s : ∀ i, (u i).Schedule) :
    Plays Γ (fun i => (s i).events (.matching (u i).beginTest))
      (fun i => GI.RAM.ShortRead.Pullback.reply (u i).x.H.subtype
        ((u i).value (.matching (u i).beginTest))) := by
  apply h.compared.congr (fun i => ((s i).matching _).symm)
  intro i
  rw [((u i).match_call (u i).beginTest).2]
  exact congrArg (fun f : (u i).x.H →* Perm (u i).x.n =>
    GI.RAM.ShortRead.Pullback.reply f ((x i).port.output (u i).start.body)) (u i).x.action

end Running

end GI.LogSquared.Wide.Wire.Payload.Joint
end
