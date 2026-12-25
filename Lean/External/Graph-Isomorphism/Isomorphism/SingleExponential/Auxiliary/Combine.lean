module

public import Isomorphism.SingleExponential.Auxiliary.Pieces

@[expose] public section

/-!
# Assembly in the order of the child archive

Every row of the archive is visited, including the failed comparisons.
The source kernel is computed from the displayed successful span coset.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset

open GI.Position.BudgetTest

namespace Sheet

theorem mem (s : Sheet) (r : s.row) : r.val ∈ s.b.rowList := by
  apply (mem_rows s.b.listed s.b.x.B.t (s.b.x.N.R.listed_complete _) _).mpr
  rw [s.b.x.N.R.listed_length s.b.I]
  exact r.property

end Sheet

namespace Filled

variable {α : Type} {Γ : Formula.Context α} {s : α → Sheet} (h : Filled Γ s)
    (r t : ∀ i, (s i).row)
    (hr : Word Γ (fun i => (s i).b.rowWord (r i).val))
    (ht : Word Γ (fun i => (s i).b.rowWord (t i).val))

include h hr ht

theorem pieces :
    Word (Γ.bindFin fun i => (s i).w.taskList.length) (fun z =>
      Pullback.reply (Pairing.u (s z.1).b)
        ((s z.1).pieces (r z.1).val (t z.1).val ((s z.1).w.taskList.get z.2))) := by
  let l := fun i => (s i).w.taskList
  let n := fun i => (l i).length
  let q := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  have gens := Rows.residual h.ready (fun i => (r i).val) hr (fun i => (s i).mem (r i))
  exact @Rows.pieceWord (Σ i, Fin (n i)) (Γ.bindFin n) (fun z => (s z.1).b)
    (h.ready.surface.liftFin n) (fun z => (r z.1).val) (fun z => (t z.1).val)
    (hr.liftFin n) (ht.liftFin n) (fun z => (s z.1).w.residual (r z.1).val)
    (Word.liftFin gens n) q (@Archive.Visible.entries α Γ (fun i => (s i).b.taskType)
      (fun i => (s i).b.taskWord) l h.tasks)
    (fun z => (s z.1).result (q z)) (@Archive.Visible.entries α Γ
      (fun i => (s i).b.taskType) (fun i => Pullback.reply (Pairing.v (s i).b) ∘ (s i).result)
      l h.answers)

theorem entry : Word Γ (fun i =>
    Pullback.reply (Pairing.u (s i).b) ((s i).entry (r i) (t i))) := by
  let l := fun i => (s i).w.taskList
  have e := h.input.collect l (fun i => (s i).pieces (r i).val (t i).val)
    (Archive.Visible.count h.tasks) (h.pieces r t hr ht)
  exact Word.congr e fun i =>
    congrArg (Pullback.reply (Pairing.u (s i).b)) ((s i).assembled (r i) (t i)).symm

end Filled
end GI.RAM.Auxiliary.SingleExponential.Mixed
