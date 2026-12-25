module

public import Isomorphism.LogSquared.PanelRAM.After

@[expose] public section

/-! # Play the exact chart transcript in either selection branch -/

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


variable {main : GI.CFSG} {x : α → Host e} {w : ∀ i, Visit (x i) main}

namespace Visit
variable {b : Host e} (w : Visit b main)

abbrev large : w.Program := w.y.setting.linked.dialogue w.y.setting.left w.y.setting.right
abbrev small : w.Program := w.y.setting.r.conversion

theorem selected (hs : w.y.setting.C.selected = true) : w.transcript = w.large :=
  ite_eq_left hs

theorem unselected (hs : ¬ w.y.setting.C.selected = true) : w.transcript = w.small :=
  ite_eq_right hs

end Visit

namespace Running
variable (h : Running Γ w)
include h
variable (s : ∀ i, (w i).Schedule)

theorem large (hs : ∀ i, (w i).y.setting.C.selected = true) :
    Plays Γ (fun i => (s i).log (w i).large) (fun i => (w i).output (w i).large) := by
  let r := fun i => (w i).value (.matching (w i).y.first)
  let p := fun i => (w i).y.setting.linked.next (w i).y.setting.left ((w i).y.setting.candidate (r i))
  apply Plays.bind (h.matching hs s) (r := fun i => (s i).log (p i))
  intro β e recv
  exact (h.reindex e).afterMatching (fun i => s (e i)) (fun i => hs (e i))
    (fun i => r (e i)) recv

theorem small :
    Plays Γ (fun i => (s i).log (w i).small) (fun i => (w i).output (w i).small) :=
  (h.ordinary s (fun i => (w i).y.setting.simple) h.given.left h.given.right).congr
    (fun _ => (List.append_nil _).symm) (fun _ => rfl)

theorem play : Plays Γ (fun i => (s i).script)
    (fun i => (w i).output (w i).transcript) := by
  apply Plays.ifTest h.given.selected
  · intro β e hs
    exact ((h.reindex e).large (fun i => s (e i)) hs).congr
      (fun i => congrArg (s (e i)).log ((w (e i)).selected (hs i)).symm)
      (fun i => congrArg (w (e i)).output ((w (e i)).selected (hs i)).symm)
  intro β e hs
  exact ((h.reindex e).small (fun i => s (e i))).congr
    (fun i => congrArg (s (e i)).log ((w (e i)).unselected (hs i)).symm)
    (fun i => congrArg (w (e i)).output ((w (e i)).unselected (hs i)).symm)

theorem run : Plays Γ (fun i => (s i).script) (fun i => (w i).response) := by
  apply Plays.finish (h.play s)
  intro β e recv
  exact (h.given.reindex e).packed (fun i => (w (e i)).raw (w (e i)).transcript) recv

end Running

end GI.LogSquared.Wide.Wire.Payload.Panel
end
