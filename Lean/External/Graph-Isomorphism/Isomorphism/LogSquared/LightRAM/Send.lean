module

public import Isomorphism.LogSquared.LightRAM.Exchange

@[expose] public section

/-! # Read and write the transcript of a successful or rejected alignment -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset


def Branch.win (r : Branch) (h : r.aim ≠ none) : Win :=
  ⟨r,r.aim.get (Option.isSome_iff_ne_none.mpr h),(Option.some_get _).symm⟩

open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} {α : Type} {Γ : Formula.Context α} {r : α → Branch} {w : α → Win}

namespace Ready

variable (h : Ready aux Γ w) (f : ∀ i, Service (w i).b)
include h

theorem outgoing (hc : Choices) : Archive.Records Γ Prod.fst (fun i => (w i).r.journal (f i)) := by
  let l := fun i => (w i).taskList
  let n := fun i => (l i).length
  have a := Rows.taskList h (Ready.eligible h)
  have t := @Archive.Visible.entries α Γ (fun i => (w i).b.taskType)
    (fun i => (w i).b.taskWord) l a
  have data := Ready.send (u := w ∘ Sigma.fst) (h.liftFin n) hc
    (fun z => (l z.1).get z.2) t (fun z => List.get_mem _ _)
  have packets := Archive.visible (l := l) (f := fun i q => Job.packet ((w i).child q))
    (Archive.Visible.count a) data
  unfold Archive.Visible Archive.Records at packets
  simp only [List.map_id] at packets
  apply packets.congr
  intro i
  dsimp only
  rw [(w i).journal,List.map_map]
  rfl

theorem resolve (z : Archive.Records Γ Prod.snd (fun i => (w i).r.journal (f i))) :
    Word Γ (fun i => (w i).r.output (f i)) := by
  have incoming : Archive.Records Γ id (fun i => ((w i).sheet (f i)).replies) := by
    unfold Archive.Records
    simp only [List.map_id]
    exact Word.congr z fun i => congrArg Replay.receipts ((w i).incoming (f i))
  have g : Filled aux Γ (fun i => (w i).sheet (f i)) := ⟨h,incoming⟩
  exact g.output.congr fun i =>
    congrArg (Pullback.reply (w i).b.x.act) ((w i).result (f i)).symm

end Ready

namespace Active

variable (h : Active aux Γ r) (f : ∀ i, Service (r i).b)
include h

theorem send (hc : Choices) : Archive.Records Γ Prod.fst (fun i => (r i).journal (f i)) := by
  unfold Archive.Records
  apply cases_word h.missing
  · apply (Word.const _ (Replay.receipts [])).congr
    intro i
    dsimp only
    rw [(r i.val).empty _ i.property,List.map_nil]
  let e := @Subtype.val α (fun i => (r i).aim ≠ none)
  exact Ready.outgoing (w := fun i => (r (e i)).win i.property) (h.reindex e) (fun i => f (e i)) hc

theorem read (z : Archive.Records Γ Prod.snd (fun i => (r i).journal (f i))) :
    Word Γ (fun i => (r i).output (f i)) := by
  apply cases_word h.missing
  · exact (Word.bit _ false).congr fun i => ((r i.val).rejected _ i.property).symm
  let e := @Subtype.val α (fun i => (r i).aim ≠ none)
  exact Ready.resolve (w := fun i => (r (e i)).win i.property) (h.reindex e)
    (fun i => f (e i)) (z.reindex e)

end Active

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
