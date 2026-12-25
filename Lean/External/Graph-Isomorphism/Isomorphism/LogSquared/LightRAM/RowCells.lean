module

public import Isomorphism.LogSquared.LightRAM.Printed
public import Isomorphism.LogSquared.LightRAM.Frame

@[expose] public section

/-! # Read the actual child packets and resolve the weighted cells -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula GI.Position GI.Position.Batches GI.Position.Batches.Mixed GI.RAM.ShortRead
open GI.RAM.Auxiliary.SingleExponential

namespace Job

variable (a : Job) (i j : a.Index)

abbrev panel : Dialogue a where
  i := i
  j := j
  f q := a.rowService i (j,q)

theorem panel_correct : (a.panel i j).Correct := by
  constructor
  · intro g
    have h := Vector.extend_eq a.z.p a.N.D a.N.hc a.C.covers a.N.x a.N.y a.service
      ⟨.inl ⟨i,j,.inl g⟩,trivial⟩
    exact congrArg (fun r => r.answer) h.symm
  · funext q
    exact congrArg ULift.down (Vector.extend_eq a.z.p a.N.D a.N.hc a.C.covers a.N.x a.N.y
      a.service ⟨.inl ⟨i,j,.inr (.inr (.inl q))⟩,trivial⟩).symm
  · funext q
    exact congrArg ULift.down (Vector.extend_eq a.z.p a.N.D a.N.hc a.C.covers a.N.x a.N.y
      a.service ⟨.inl ⟨i,j,.inr (.inr (.inr q))⟩,trivial⟩).symm

theorem panel_output : Pullback.reply a.act (a.cell i j) = (a.panel i j).output := by
  unfold cell entry Vector.entry
  erw [Query.run_substitute]
  rfl

abbrev record : Exchange := (a.packet,a.answer)

theorem lower_record (q : a.N.Vector a.z.p i) :
    (a.lower i q).map record = (a.panel i j).exchange q := by
  unfold Dialogue.exchange Exchange.atQuestion
  by_cases h : a.N.Valid a.z.p i q
  · let b := a.N.canonical a.z.p i q
    erw [a.lower_eq i q h b rfl,Option.map_some,Option.map_some]
    have e := Vector.extend_eq a.z.p a.N.D a.N.hc a.C.covers a.N.x a.N.y a.service
      ⟨.inl ⟨i,j,.inr (.inl q)⟩,h⟩
    apply congrArg some
    refine Prod.ext ?_ ?_
    · rfl
    change (a.below i q h b).answer = _
    rw [answer,(a.below i q h b).plan_eq]
    exact congrArg (fun r => Pullback.reply (a.childAct i)
      r.down.answer) e
  · unfold lower
    simp only [dite_eq_right h,Option.map_none]

theorem journal : (a.calls i j).map record = (a.panel i j).journal := by
  unfold calls entry
  erw [Vector.entry,Query.requests_substitute]
  simp only [Query.requests_request,← List.map_eq_flatMap,List.filterMap_map]
  erw [List.map_filterMap]
  exact congrArg (fun k =>
    (((a.panel i j).run.requests (a.panel i j).f).filterMap Stages.vectorPick).filterMap k)
    (funext (a.lower_record i j))

theorem packets : (a.calls i j).map packet = (a.panel i j).journal.map Prod.fst := by
  rw [← a.journal,List.map_map]
  rfl

theorem results : (a.calls i j).map answer = (a.panel i j).journal.map Prod.snd := by
  rw [← a.journal,List.map_map]
  rfl

end Job

variable {α : Type} {Γ : Formula.Context α} {t : α → Job} {i k : ∀ b, (t b).Index}
    {aux : GI.RAM.Auxiliary.SingleExponential.Solver}

theorem Cell.printed (h : Cell aux Γ t i k)
    (u : GI.RAM.Auxiliary.SingleExponential.Physical aux) (hc : Choices) :
    Printed aux Γ (fun b => (t b).panel (i b) (k b)) :=
  ⟨fun b => (t b).panel_correct (i b) (k b),h.visible,
    h.source,h.target,h.cut,h.jobs,h.cap,u,hc⟩

theorem cells_of_physical (u : GI.RAM.Auxiliary.SingleExponential.Physical aux) (hc : Choices) :
    Cells aux where
  collect := by
    intro α Γ t i k h
    have data := (h.printed u hc).outgoing
    exact Word.congr data fun b => congrArg Replay.receipts ((t b).packets (i b) (k b)).symm
  resolve := by
    intro α Γ t i k h d
    have parse := (h.printed u hc).output
    have data := parse (Word.congr d fun b => congrArg Replay.receipts
      ((t b).results (i b) (k b)))
    exact data.congr fun b => ((t b).panel_output (i b) (k b)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
