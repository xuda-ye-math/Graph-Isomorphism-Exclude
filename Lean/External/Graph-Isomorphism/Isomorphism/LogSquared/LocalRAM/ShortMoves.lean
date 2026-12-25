module

public import Isomorphism.LogSquared.LocalRAM.ReadColumns

@[expose] public section

/-! # The shortened requests and pullbacks use the grouped panels -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

namespace Row

variable {α : Type} {Γ : Formula.Context α} {x : α → Row}

variable {δ : Type} {Λ : Context δ} {y : δ → Job} {e : α → δ}
    (hy : Job.Reads Λ y) (inc : Inclusion Λ Γ e)
    (hd : ∀ i, (x i).u.d = (y (e i)).d)
    (hm : Num Γ (fun i => (x i).u.m))
    (hl : Panel.Known Γ (fun i => (x i).smallLeft))
    (hr : Panel.Known Γ (fun i => (x i).smallRight))

include hy inc hd hm hl

theorem shortFirstMove : Move Γ (fun i => (x i).short) (fun i => (x i).shortCode)
    (fun i => (x i).short.first) := by
  refine of_packets (D := fun i => (x i).short) (code := fun i => (x i).shortCode)
    (g := fun i => (x i).short.first) hy inc (fun i _ => hd i) ?_ ?_
  · intro β f z hz
    have hp := (shortColumns (x := fun i => x (f i)) (hl.reindex f) z hz).2.1
    have col := Paired.coset_project (fun i => (x (f i)).left.E)
      (fun i => ((x (f i)).left.left (x (f i)).right)) z (fun i => (x (f i)).left.E.permutation) hp
    have pkt := (hl.reindex f).early_request (hm.reindex f)
      (fun i => (z i).project ((x (f i)).left.left (x (f i)).right)) col
    dsimp only [GI.Quartic.OrdinaryRAM.Regular.visibleUpper] at pkt
    dsimp only [short,early,Linked.Presented.Side.Ticket.frame]
    exact ⟨hm.reindex f,pkt⟩
  intro β f z hz r reply
  have cols := shortColumns (x := fun i => x (f i)) (hl.reindex f) z hz
  have panel := hl.reindex f
  have n := panel.topDegree.add panel.marks
  dsimp only [short,early,Linked.Presented.Side.Ticket.restore,Linked.Presented.Side.Ticket.job] at reply ⊢
  exact Paired.early_answer (fun i => (x (f i)).left.E)
    (fun i => (x (f i)).shortNumber) (fun i => ((x (f i)).left.left (x (f i)).right)) z
    (n.add n) n cols.1 cols.2.1 panel.old panel.relations r reply

include hr in
theorem shortSecondMove : Move Γ (fun i => (x i).short) (fun i => (x i).shortCode)
    (fun i => (x i).short.second) := by
  refine of_packets (D := fun i => (x i).short) (code := fun i => (x i).shortCode)
    (g := fun i => (x i).short.second) hy inc (fun i _ => hd i) ?_ ?_
  · intro β f z hz
    have hp := (shortColumns (x := fun i => x (f i)) (hl.reindex f) z hz).2.2
    have col := Paired.coset_project (fun i => (x (f i)).right.E)
      (fun i => ((x (f i)).left.right (x (f i)).right)) z (fun i => (x (f i)).right.E.permutation) hp
    have pkt := (hr.reindex f).early_request (hm.reindex f)
      (fun i => (z i).project ((x (f i)).left.right (x (f i)).right)) col
    dsimp only [GI.Quartic.OrdinaryRAM.Regular.visibleUpper] at pkt
    dsimp only [short,early,Linked.Presented.Side.Ticket.frame]
    exact ⟨hm.reindex f,pkt⟩
  intro β f z hz r reply
  have cols := shortColumns (x := fun i => x (f i)) (hl.reindex f) z hz
  have panel := hr.reindex f
  have n := panel.topDegree.add panel.marks
  dsimp only [short,early,Linked.Presented.Side.Ticket.restore,Linked.Presented.Side.Ticket.job] at reply ⊢
  exact Paired.early_answer (fun i => (x (f i)).right.E)
    (fun i => (x (f i)).shortNumber) (fun i => ((x (f i)).left.right (x (f i)).right)) z
    (n.add n) n cols.1 cols.2.2 panel.old panel.relations r reply

end Row

end Bilateral
end GI.LogSquared.Wide.Wire
end
