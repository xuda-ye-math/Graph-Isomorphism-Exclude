module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.PlayFrame

@[expose] public section

/-!
# The first successful column in an ordered row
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


open Layers GI.RAM.Quartic.Aligned

theorem pick_index {I G : Type} (r : I → Sparse.Cell G) (l : List I) :
    (Sparse.pick r l).map Prod.fst = l.find? (fun i => (r i).isSome) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Sparse.pick,List.find?_cons]
    cases r i
    · exact ih
    · rfl

structure Record {α : Type} (Γ : Formula.Context α) (u : α → Source)
    (r : ∀ i, (u i).Row) : Prop where
  fields : Fields Γ u
  data : Word Γ (fun i => (u i).rowPacket (r i))

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}

namespace Record

variable {r : ∀ i, (u i).Row} (h : Record Γ u r)

include h

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (p : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (p i) z = Γ.val i (e z)) :
    Record Δ (fun z => u (e z)) (fun z => r (e z)) :=
  ⟨h.fields.pull e p he,h.data.pull e p he⟩

theorem read (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Jobs.vectorReply (u i).N (r i ((u i).roster.get (j i)))) :=
  readFin (fun i a => Jobs.vectorReply (u i).N (r i ((u i).roster.get a))) h.data j hj

theorem entry (a : ∀ i, (u i).Label)
    (ha : Num Γ (fun i => ((u i).number (a i)).val)) :
    Word Γ (fun i => Jobs.vectorReply (u i).N (r i (a i))) := by
  apply (h.read (fun i => (u i).number (a i)) ha).congr
  intro i
  rw [(u i).at_number]

theorem test : Num (Γ.bindFin fun i => (u i).roster.length)
    (fun z => bit ((r z.1 ((u z.1).roster.get z.2)).isSome = true)) := by
  let n := fun i => (u i).roster.length
  have h' := h.pull (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
  have hr := h'.read Sigma.snd (Num.finIndex Γ n)
  apply (hr.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
  intro z
  cases r z.1 ((u z.1).roster.get z.2)
  · exact (bit_false (by decide : ¬(false = true))).symm
  · exact (bit_true (by decide : true = true)).symm

theorem empty : Num Γ (fun i => bit ((u i).pick (r i) = none)) := by
  apply (find_none (l := fun i => (u i).roster) (q := fun i a => (r i a).isSome)
    h.fields.count h.test).congr
  intro i
  rw [← pick_index,Option.map_eq_none_iff]

theorem selected (p : ∀ i, (u i).Pivot)
    (hp : ∀ i, (u i).pick (r i) = some (p i)) :
    Num Γ (fun i => ((u i).number (p i).1).val) := by
  have hs (i : α) : (u i).roster.find? (fun a => (r i a).isSome) = some (p i).1 := by
    rw [← pick_index]
    exact congrArg (Option.map Prod.fst) (hp i)
  obtain ⟨j,hj,he⟩ := find_some (l := fun i => (u i).roster)
    (q := fun i a => (r i a).isSome) h.fields.count h.test hs
  apply hj.congr
  intro i
  rw [← he,(u i).number_get]

theorem representative (p : ∀ i, (u i).Pivot)
    (hp : ∀ i, (u i).pick (r i) = some (p i)) :
    Scan.Table Γ (fun i => Jobs.cover (u i).N (p i).2.rep) := by
  have hr := h.entry (fun i => (p i).1) (h.selected p hp)
  have hv := (Response.parts (fun i => Jobs.cover (u i).N)
    (fun i => r i (p i).1) h.fields.leaf.degree hr).2
  apply Word.congr hv
  intro i
  dsimp only
  have h₁ : r i (p i).1 = some (p i).2 := (Sparse.picked (hp i)).2
  rw [h₁]
  rfl

end Record

theorem Cells.row {w : ∀ i, (u i).Grid} (h : Cells Γ u w) (a : ∀ i, (u i).Label)
    (ha : Num Γ (fun i => ((u i).number (a i)).val)) :
    Record Γ u (fun i => w i (a i)) := by
  refine ⟨h.fields,?_⟩
  apply (readFin (fun i => (u i).rowBytes (w i)) h.matrix
    (fun i => (u i).number (a i)) ha).congr
  intro i
  dsimp only [Source.rowBytes]
  rw [(u i).at_number]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
