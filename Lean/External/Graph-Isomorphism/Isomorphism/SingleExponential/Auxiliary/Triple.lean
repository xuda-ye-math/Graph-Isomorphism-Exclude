module

public import Isomorphism.SingleExponential.Auxiliary.Combine

@[expose] public section

/-!
# The three-subset solver on a successful weighted alignment

The displayed cells of the triple solver include the inactive masks.
Two inactive masks receive the entire product group. Crossing the
boundary always returns the empty answer.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset

open GI.Position.BudgetTest GI.Tables.Subset

namespace Sheet

variable (s : Sheet) (r t : s.b.rowType)

theorem active (hr : s.valid r) (ht : s.valid t) :
    s.cells r t = s.entry ⟨r,hr⟩ ⟨t,ht⟩ := by
  let := BudgetTest.valid (X := s.b.I) s.b.x.B.t
  simp only [cells,pad,dite_eq_left hr,dite_eq_left ht]

theorem fallback (h : ¬(s.valid r ∧ s.valid t)) :
    let := BudgetTest.valid (X := s.b.I) s.b.x.B.t
    s.cells r t = if ¬s.valid r ∧ ¬s.valid t then whole s.gens else none := by
  let := BudgetTest.valid (X := s.b.I) s.b.x.B.t
  by_cases hr : s.valid r
  · have ht : ¬s.valid t := fun e => h ⟨hr,e⟩
    simp [cells,pad,hr,ht]
  by_cases ht : s.valid t <;> simp [cells,pad,hr,ht]

end Sheet

private theorem optional {X : Type} (F : Option X → Bits) (empty : F none = [false])
    (x : Option X) (p : Prop) [Decidable p] :
    (if bit p = 1 then F x else [false]) = F (if p then x else none) := by
  by_cases h : p
  · rw [bit_true h,ite_eq_left rfl,ite_eq_left h]
  · rw [bit_false h,ite_eq_right zero_ne_one,ite_eq_right h,empty]

namespace Filled

variable {α : Type} {Γ : Formula.Context α} {s : α → Sheet} (h : Filled Γ s)
include h

theorem padded (r t : ∀ i, (s i).b.rowType)
    (hr : Word Γ (fun i => (s i).b.rowWord (r i)))
    (ht : Word Γ (fun i => (s i).b.rowWord (t i))) :
    Word Γ (fun i => Pullback.reply (Pairing.u (s i).b) ((s i).cells (r i) (t i))) := by
  let P := fun i => (s i).valid (r i) ∧ (s i).valid (t i)
  have pr := Rows.validBit h.ready.surface r hr
  have pt := Rows.validBit h.ready.surface t ht
  apply cases_word (P := P) (bit_and pr pt)
  · let e := @Subtype.val α P
    have w := (h.reindex e).entry (fun i => ⟨r (e i),i.property.1⟩)
      (fun i => ⟨t (e i),i.property.2⟩) (hr.reindex e) (ht.reindex e)
    exact w.congr fun i => congrArg (Pullback.reply (Pairing.u (s (e i)).b))
      ((s (e i)).active _ _ i.property.1 i.property.2).symm
  · let e := @Subtype.val α (fun i => ¬ P i)
    have both := (bit_and (bit_not pr) (bit_not pt)).reindex e
    apply (Word.iteEq both (Num.const _ 1) (h.reindex e).input.roots (Word.bit _ false)).congr
    intro i
    dsimp only
    rw [(s i.val).fallback _ _ i.property]
    let := BudgetTest.valid (X := (s i.val).b.I) (s i.val).b.x.B.t
    exact optional (Pullback.reply (Pairing.u (s i.val).b)) rfl (whole (s i.val).gens)
      (¬(s i.val).valid (r i.val) ∧ ¬(s i.val).valid (t i.val))

theorem display : GI.RAM.SingleExponential.Subset.Display Γ (fun i => (s i).mode) where
  toInput := h.input
  entries e k he I J P Q R S p q u v y z :=
    (h.pull e k he).padded (fun i => (I i,P i,R i)) (fun i => (J i,Q i,S i))
      (Cut.Budget.pack (b := fun i => (s (e i)).b) (r := fun i => (I i,P i,R i)) p u y)
      (Cut.Budget.pack (b := fun i => (s (e i)).b) (r := fun i => (J i,Q i,S i)) q v z)

theorem solved : Word Γ (fun i => Pullback.reply (Pairing.u (s i).b) (s i).solved) :=
  (GI.RAM.SingleExponential.Subset.answer h.display).congr fun i => (s i).agrees

end Filled
end GI.RAM.Auxiliary.SingleExponential.Mixed
