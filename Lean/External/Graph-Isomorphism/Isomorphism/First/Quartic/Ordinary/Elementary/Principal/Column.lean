module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Rebuild

@[expose] public section

/-!
# The omitted column after successful sparse comparison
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


namespace Source

variable (s : Source) (r : s.Row) (w : s.Grid) (c : s.Pivot)

abbrev filled := Sparse.fill s.roster s.base c.1 c.2.rep r w

theorem next (hb : s.Blank w c.1) (ht : s.Ready w c.1)
    (a : s.Label) (ha : a ≠ s.base) : ∃ p : s.Pivot, s.pick (w a) = some p := by
  obtain ⟨j,v,h⟩ := Sparse.row_found s.roster s.base c.1 w
    (s.task.typeList_full s.x.F) ht a ha
  rw [Padded.pick_erase _ _ (hb a)] at h
  exact ⟨(j,v),h⟩

theorem missing (hb : s.Blank w c.1) (a b : s.Label) (ha : a ≠ s.base)
    (he : b = c.1) (p : s.Pivot) (hp : s.pick (w a) = some p) :
    s.filled r w c a b = Sparse.rebuild c.2.rep (r p.1) (w a p.1) := by
  have h₁ := (Sparse.picked hp).2
  unfold pick at hp
  rw [filled,Sparse.fill,ite_eq_right ha,ite_eq_left he,
    Padded.pick_erase _ _ (hb a),hp,h₁]
  rfl

end Source

structure Repair {α : Type} (Γ : Formula.Context α) (u : α → Source)
    (r : ∀ i, (u i).Row) (w : ∀ i, (u i).Grid) (c : ∀ i, (u i).Pivot) : Prop where
  first : Record Γ u r
  second : Cells Γ u w
  pivot : ∀ i, (u i).pick (r i) = some (c i)
  blank : ∀ i, (u i).Blank (w i) (c i).1
  ready : ∀ i, (u i).Ready (w i) (c i).1

namespace Repair

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {r : ∀ i, (u i).Row} {w : ∀ i, (u i).Grid} {c : ∀ i, (u i).Pivot}
    (h : Repair Γ u r w c)

include h

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (p : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (p i) z = Γ.val i (e z)) :
    Repair Δ (fun z => u (e z)) (fun z => r (e z)) (fun z => w (e z))
      (fun z => c (e z)) :=
  ⟨h.first.pull e p he,h.second.pull e p he,fun z => h.pivot (e z),
    fun z => h.blank (e z),fun z => h.ready (e z)⟩

theorem reindex {β : Type} (e : β → α) :
    Repair (Γ.reindex e) (fun z => u (e z)) (fun z => r (e z)) (fun z => w (e z))
      (fun z => c (e z)) :=
  h.pull e id (fun _ _ => rfl)

theorem column (a b : ∀ i, (u i).Label)
    (ha : Num Γ (fun i => ((u i).number (a i)).val))
    (hne : ∀ i, a i ≠ (u i).base) (he : ∀ i, b i = (c i).1) :
    Word Γ (fun i => Jobs.vectorReply (u i).N ((u i).filled (r i) (w i) (c i) (a i) (b i))) := by
  choose p hp using fun i => (u i).next (w i) (c i) (h.blank i) (h.ready i) (a i) (hne i)
  have row := h.second.row a ha
  have k := row.selected p hp
  have left := h.first.entry (fun i => (p i).1) k
  have right := row.entry (fun i => (p i).1) k
  apply (Response.rebuild (fun i => Jobs.cover (u i).N) (fun i => (c i).2.rep)
    (fun i => r i (p i).1) (fun i => w i (a i) (p i).1) h.first.fields.leaf.degree
    (h.first.representative c h.pivot) left right).congr
  exact fun i => congrArg (Jobs.vectorReply (u i).N)
    ((u i).missing (r i) (w i) (c i) (h.blank i) (a i) (b i)
      (hne i) (he i) (p i) (hp i)).symm

end Repair

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
