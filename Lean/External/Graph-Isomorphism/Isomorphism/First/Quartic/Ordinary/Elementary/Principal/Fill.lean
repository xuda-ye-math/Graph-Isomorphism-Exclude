module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Column

@[expose] public section

/-!
# Writing all restored answers in the original order
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open GI.RAM.Quartic.Aligned

namespace Repair

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {r : ∀ i, (u i).Row} {w : ∀ i, (u i).Grid} {c : ∀ i, (u i).Pivot}
    (h : Repair Γ u r w c)

include h

theorem other (a b : ∀ i, (u i).Label)
    (ha : Num Γ (fun i => ((u i).number (a i)).val))
    (hb : Num Γ (fun i => ((u i).number (b i)).val))
    (hne : ∀ i, a i ≠ (u i).base) :
    Word Γ (fun i => Jobs.vectorReply (u i).N ((u i).filled (r i) (w i) (c i) (a i) (b i))) := by
  apply cases_word (labelEqBit (u := u) b (fun i => (c i).1) hb (h.first.selected c h.pivot))
  · exact (h.reindex Subtype.val).column _ _ (ha.reindex Subtype.val)
      (fun z => hne z.val) (fun z => z.property)
  · apply ((h.second.entry a b ha hb).reindex Subtype.val).congr
    intro i
    rw [Source.filled,Sparse.fill,ite_eq_right (hne i.val),ite_eq_right i.property]
    rfl

theorem entry (a b : ∀ i, (u i).Label)
    (ha : Num Γ (fun i => ((u i).number (a i)).val))
    (hb : Num Γ (fun i => ((u i).number (b i)).val)) :
    Word Γ (fun i => Jobs.vectorReply (u i).N ((u i).filled (r i) (w i) (c i) (a i) (b i))) := by
  apply cases_word (labelEqBit (u := u) a (fun i => (u i).base)
    ha (h.first.fields.index _ h.first.fields.anchor))
  · apply ((h.first.entry b hb).reindex Subtype.val).congr
    intro i
    rw [Source.filled,Sparse.fill,ite_eq_left i.property]
    rfl
  · exact (h.reindex Subtype.val).other _ _ (ha.reindex Subtype.val) (hb.reindex Subtype.val)
      (fun z => z.property)

theorem row (a : ∀ i, (u i).Label) (ha : Num Γ (fun i => ((u i).number (a i)).val)) :
    Word Γ (fun i => (u i).rowPacket ((u i).filled (r i) (w i) (c i) (a i))) := by
  let n := fun i => (u i).roster.length
  have h' := h.pull (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
  apply Common.Fields.tabulate (f := fun i k => Jobs.vectorReply (u i).N
    ((u i).filled (r i) (w i) (c i) (a i) ((u i).roster.get k))) h.first.fields.count
  exact h'.entry (fun z => a z.1) _ (ha.liftFin n)
    (h'.first.fields.index _ (h'.first.fields.projection Sigma.snd (Num.finIndex Γ n)))

theorem cells :
    Cells Γ u (fun i => (u i).filled (r i) (w i) (c i)) := by
  let n := fun i => (u i).roster.length
  have h' := h.pull (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
  refine ⟨h.first.fields,?_⟩
  apply Common.Fields.tabulate (f := fun i => (u i).rowBytes
    ((u i).filled (r i) (w i) (c i))) h.first.fields.count
  exact h'.row _ (h'.first.fields.index _
    (h'.first.fields.projection Sigma.snd (Num.finIndex Γ n)))

end Repair

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
