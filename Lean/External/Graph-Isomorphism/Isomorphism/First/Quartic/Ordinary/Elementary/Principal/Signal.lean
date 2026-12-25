module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Lookup
public import GIMachine.First.Atom.Pointwise.Columns

@[expose] public section

/-!
# Synchronized actions from lists of row permutations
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

variable (s : Source) (z : s.Sync)

def rowTable := s.roster.map fun a => Jobs.cover s.N (s.row z a)

theorem outer_row (a : s.Label) : s.task.top s.x.F (s.row z a) = (s.outer z).val :=
  congrArg Subtype.val (s.quotient.row_top s.N.action z a)

end Source

structure Signal {α : Type} (Γ : Formula.Context α) (u : α → Source)
    (z : ∀ i, (u i).Sync) : Prop where
  fields : Fields Γ u
  rows : PermList Γ (fun i => (u i).rowTable (z i))

namespace Signal

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {z : ∀ i, (u i).Sync} (h : Signal Γ u z)

include h

theorem liftFin (k : α → ℕ) :
    Signal (Γ.bindFin k) (fun w => u w.1) (fun w => z w.1) :=
  ⟨h.fields.liftFin k,Word.liftFin h.rows k⟩

theorem rowAt (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i =>
      Jobs.cover (u i).N ((u i).row (z i) ((u i).roster.get (j i)))) :=
  Atom.Probe.get (l := fun i => (u i).roster)
    (f := fun i a => Jobs.cover (u i).N ((u i).row (z i) a))
    h.rows h.fields.leaf.degree (i := j) hj

theorem outer : Scan.Table Γ (fun i => ((u i).outer (z i)).val) := by
  let j : ∀ i, (u i).Index := fun i => ⟨0,(u i).available⟩
  let g := fun i => (u i).row (z i) ((u i).roster.get (j i))
  have hg := h.rowAt j (Num.const _ 0)
  have ht := Affine.TopOnly.Columns.forward (fun i => Jobs.cover (u i).N)
    (fun i => (u i).task.top (u i).x.F) (fun i => (u i).N.gens)
    (fun i => (u i).view.faithful) h.fields.leaf.degree h.fields.degree
    h.fields.leaf.perms h.fields.top g
    (fun i => (u i).N.generated.symm ▸ Subgroup.mem_top _) hg
  exact Word.congr ht fun i => congrArg (Codec.permutation _).put
    ((u i).outer_row (z i) ((u i).roster.get (j i)))

variable (t : ∀ i, (u i).Position) (ht : Num Γ (fun i => (t i).val))

include ht in
theorem inverseTag : Num Γ (fun i => ((u i).tag ((u i).copy (z i)⁻¹ (t i))).val) := by
  let j := fun i => (u i).tag (t i)
  let g := fun i => (u i).row (z i) ((u i).roster.get (j i))
  have hj := Numbering.read (fun i => (u i).tag) h.fields.tags t ht
  have hx := h.fields.movedIndex j hj g (h.rowAt j hj)
  exact hx.congr fun i => congrArg Fin.val ((u i).copy_tag (z i) (t i)).symm

include ht in
theorem inverseOld : Num Γ (fun i => ((u i).old ((u i).copy (z i)⁻¹ (t i))).val) := by
  let j := fun i => (u i).tag (t i)
  let g := fun i => (u i).row (z i) ((u i).roster.get (j i))
  have hj := Numbering.read (fun i => (u i).tag) h.fields.tags t ht
  have ho := Numbering.read (fun i => (u i).old) h.fields.oldPoints t ht
  have hg := h.rowAt j hj
  have hy := ((h.fields.point g hg).inv h.fields.size).apply
    (j := fun i => (u i).old (t i)) ho
  exact hy.congr fun i => congrArg Fin.val ((u i).copy_old (z i) (t i)).symm

include ht in
theorem inverseValue : Num Γ (fun i => ((u i).copy (z i)⁻¹ (t i)).val) :=
  Numbering.locatePair (fun i => (u i).tag) (fun i => (u i).old)
    h.fields.tags h.fields.oldPoints (fun i => (u i).unique)
    (fun i => (u i).copy (z i)⁻¹ (t i)) (h.inverseTag t ht) (h.inverseOld t ht)

theorem inverseCopies : Scan.Table Γ (fun i => (u i).copy (z i)⁻¹) := by
  let k := fun i => (u i).carriers.length
  have he := (h.liftFin k).inverseValue (fun w => w.2) (Num.finIndex Γ k)
  exact Scan.table (p := fun i => (u i).copy (z i)⁻¹) (k := k) h.fields.copiedSize he

theorem copies : Scan.Table Γ (fun i => (u i).copy (z i)) := by
  apply Word.congr (h.inverseCopies.inv h.fields.copiedSize)
  intro i
  simp only [map_inv,inv_inv]

theorem permutation : Scan.Table Γ (fun i => (u i).chart.map (z i)) :=
  Atom.Pointwise.join_table h.fields.degree h.fields.copiedSize h.outer h.copies
    (fun i => (u i).chart_left (z i)) (fun i => (u i).chart_right (z i))

end Signal

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
