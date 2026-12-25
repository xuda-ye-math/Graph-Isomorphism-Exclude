module

public import Isomorphism.LogSquared.LocalRAM.ReadColumns

@[expose] public section

/-! # The expanded projections carry the respective lists of relations -/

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
    (J : ∀ i, (x i).Join)
    (hl : Panel.Known Γ (fun i => (x i).largeLeft))
    (hr : Panel.Known Γ (fun i => (x i).largeRight))
    (hlr : PermList Γ (fun i => (J i).first.relations.map (x i).longLeft.presented.permutation))
    (hrr : PermList Γ (fun i => (J i).second.relations.map (x i).longRight.presented.permutation))

include hy inc hd hm hl

include hlr in
theorem longFirstMove : Move Γ (fun i => ((x i).long (J i))) (fun i => (x i).longCode)
    (fun i => ((x i).long (J i)).first) := by
  refine of_packets (D := fun i => ((x i).long (J i))) (code := fun i => (x i).longCode)
    (g := fun i => ((x i).long (J i)).first) hy inc (fun i _ => hd i) ?_ ?_
  · intro β f z hz
    have hp := (longColumns (x := fun i => x (f i)) (hl.reindex f) z hz).2.1
    have col := Paired.coset_project (fun i => (x (f i)).longLeft.presented)
      (fun i => (x (f i)).longFirst) z (fun i => (x (f i)).longLeft.presented.permutation) hp
    have pkt := (hl.reindex f).late_request (hm.reindex f)
      (fun i => (z i).project (x (f i)).longFirst) col (fun i => (J (f i)).first) (hlr.reindex f)
    dsimp only [GI.Quartic.OrdinaryRAM.Regular.visibleUpper] at pkt
    dsimp only [long,late,Linked.Presented.Side.Join.Ticket.frame]
    exact ⟨hm.reindex f,pkt⟩
  intro β f z hz r reply
  have cols := longColumns (x := fun i => x (f i)) (hl.reindex f) z hz
  have panel := hl.reindex f
  have n := panel.topDegree.add panel.marks
  dsimp only [long,late,Linked.Presented.Side.Join.Ticket.restore,Linked.Presented.Side.Join.Ticket.job] at reply ⊢
  exact Paired.late_answer (fun i => (x (f i)).longLeft.presented)
    (fun i => (x (f i)).longNumber) (fun i => (x (f i)).longFirst) z
    (n.add n) n cols.1 cols.2.1 panel.old (fun i => (J (f i)).first) (hlr.reindex f) r reply

include hr hrr in
theorem longSecondMove : Move Γ (fun i => ((x i).long (J i))) (fun i => (x i).longCode)
    (fun i => ((x i).long (J i)).second) := by
  refine of_packets (D := fun i => ((x i).long (J i))) (code := fun i => (x i).longCode)
    (g := fun i => ((x i).long (J i)).second) hy inc (fun i _ => hd i) ?_ ?_
  · intro β f z hz
    have hp := (longColumns (x := fun i => x (f i)) (hl.reindex f) z hz).2.2
    have col := Paired.coset_project (fun i => (x (f i)).longRight.presented)
      (fun i => (x (f i)).longSecond) z (fun i => (x (f i)).longRight.presented.permutation) hp
    have pkt := (hr.reindex f).late_request (hm.reindex f)
      (fun i => (z i).project (x (f i)).longSecond) col (fun i => (J (f i)).second) (hrr.reindex f)
    dsimp only [GI.Quartic.OrdinaryRAM.Regular.visibleUpper] at pkt
    dsimp only [long,late,Linked.Presented.Side.Join.Ticket.frame]
    exact ⟨hm.reindex f,pkt⟩
  intro β f z hz r reply
  have cols := longColumns (x := fun i => x (f i)) (hl.reindex f) z hz
  have panel := hr.reindex f
  have n := panel.topDegree.add panel.marks
  dsimp only [long,late,Linked.Presented.Side.Join.Ticket.restore,Linked.Presented.Side.Join.Ticket.job] at reply ⊢
  exact Paired.late_answer (fun i => (x (f i)).longRight.presented)
    (fun i => (x (f i)).longNumber) (fun i => (x (f i)).longSecond) z
    (n.add n) n cols.1 cols.2.2 panel.old (fun i => (J (f i)).second) (hrr.reindex f) r reply

end Row

end Bilateral
end GI.LogSquared.Wide.Wire
end
