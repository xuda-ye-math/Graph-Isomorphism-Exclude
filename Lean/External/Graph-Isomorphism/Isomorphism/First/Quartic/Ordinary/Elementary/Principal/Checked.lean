module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Submit
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Packet

@[expose] public section

/-!
# Projecting a verified grid into the numbered top table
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

variable (s : Source)

abbrev Table := GI.Tables.Input s.Top
abbrev rows := topAction s.N s.gamma s.task.leaf.simple s.task.leaf.positive s.quotient
abbrev projected (w : s.Grid) :=
  topGrid s.N s.gamma s.task.leaf.simple s.task.leaf.positive w s.quotient

abbrev checked (w : s.Grid) := checkedTop s.N s.gamma s.task.leaf.simple
  s.task.leaf.positive w s.quotient s.presentation

abbrev Valid (w : s.Grid) := Linked.validate s.presentation s.rows (s.projected w) = true
abbrev table (w : s.Grid) (h : s.Valid w) :=
  Linked.checked s.presentation s.rows (s.projected w) h

theorem checked_eq (w : s.Grid) (h : s.Valid w) : s.checked w = some (s.table w h) := by
  unfold checked checkedTop
  exact dite_eq_left h

def rowImage (z : s.Sync) := (Codec.permutation s.roster.length).put (s.permLabels z)

theorem row_column :
    Batch.encode (s.N.gens.map s.together) s.rowImage =
      (Codec.permutation s.roster.length).list.put (s.presentation.gens.map s.rows.toPerm) := by
  have he := Batch.double (s.N.gens.map s.together) s.outer s.rows.toPerm
    (Codec.permutation s.roster.length) s.rowImage (fun _ => rfl)
  rw [he]
  change _ = (Codec.permutation _).list.put
    ((s.N.gens.map (s.task.top s.x.F).rangeRestrict).map s.rows.toPerm)
  simp only [List.map_map]
  rfl

theorem source_column : s.N.gens.map (s.task.top s.x.F) =
    s.presentation.gens.map s.readout := by
  change _ = (s.N.gens.map (s.task.top s.x.F).rangeRestrict).map s.readout
  rw [List.map_map]
  rfl

def display (I : s.Table) := TablePacket.display s.readout s.presentation.gens I

end Source

theorem printRows : Printable Source.rowImage := by
  intro α Γ u z h
  exact h.labels

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h


theorem rowColumn :
    PermList Γ (fun i => (u i).presentation.gens.map (u i).rows.toPerm) :=
  (h.diagonal printRows).congr fun i => (u i).row_column

theorem sourceColumn :
    PermList Γ (fun i => (u i).presentation.gens.map (u i).readout) :=
  Word.congr h.top fun i => congrArg (Codec.permutation _).list.put (u i).source_column

end Fields

namespace Cells

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Cells Γ u w)

include h


theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Cells Δ (fun z => u (e z)) (fun z => w (e z)) :=
  ⟨h.fields.pull e r he,h.matrix.pull e r he⟩

theorem projected (j k : ∀ i, (u i).Index)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => Jobs.response (u i).readout
      ((u i).projected (w i) (j i) (k i))) :=
  h.fields.projected _ (h.read j k hj hk)

theorem checkedPacket (hv : ∀ i, (u i).Valid (w i)) :
    Word Γ (fun i => ((u i).display ((u i).table (w i) (hv i))).encode) := by
  apply TablePacket.assemble (fun i => (u i).readout) (fun i => (u i).presentation.gens)
    (fun i => (u i).table (w i) (hv i)) h.fields.degree h.fields.count
    h.fields.sourceColumn h.fields.rowColumn
  intro β Δ e r he j k hj hk
  exact (h.pull e r he).projected j k hj hk

end Cells

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
