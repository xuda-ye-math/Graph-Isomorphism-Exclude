module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Action

@[expose] public section

/-!
# Packing synchronized elements into the orbit chart

One visible common top and the ordered row entries suffice. Each
row yields a permutation of the fixed block. The numbered wreath
permutation then occupies the part following the common top.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h


theorem liftFin (k : α → ℕ) : Fields (Γ.bindFin k) (fun i => u i.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

section

variable (z : ∀ i, (u i).Sync)
    (top : Scan.Table Γ (fun i => (u i).projected.action ((u i).quotientRows.outer (z i))))
    (rows : Scan.Table (Γ.bindFin (fun i => (u i).L.count))
      (fun k => Jobs.cover (u k.1).N ((u k.1).quotientRows.atRow (z k.1) k.2)))

include top rows

theorem packed_rows : Scan.Table Γ (fun i =>
    Wreath.numbered (u i).L.count (MonoidHom.id (Perm (u i).blockWidth))
      ((u i).rowBlocks (z i))) := by
  let n := fun i => (u i).L.count
  refine Affine.Seed.numbered (fun i => (u i).rowBlocks (z i))
    (h.blockWidth hw) h.count (h.actionColumn.element
      (fun i => (u i).quotientRows.outer (z i)) top) ?_
  exact (h.liftFin n).letter (hw.liftFin n) Sigma.snd (Num.finIndex Γ n)
    (fun k => (u k.1).quotientRows.atRow (z k.1) k.2) rows

theorem fullChart : Scan.Table Γ (fun i => (u i).fullChart (z i)) :=
  ShortRead.block_table h.basic.degree (h.count.add (h.count.mul (h.blockWidth hw)))
    top (h.packed_rows hw z top rows)

end

theorem together (g : ∀ i, (u i).N.G)
    (hg : Scan.Table Γ (fun i => Jobs.cover (u i).N (g i))) :
    Scan.Table Γ (fun i => (u i).fullChart ((u i).quotientRows.together (g i))) :=
  h.fullChart hw (fun i => (u i).quotientRows.together (g i))
    (h.quotientColumn.element g hg) (hg.liftFin (fun i => (u i).L.count))

theorem together_list (l : ∀ i, List (u i).N.G)
    (hl : PermList Γ (fun i => (l i).map (Jobs.cover (u i).N))) :
    PermList Γ (fun i => ((l i).map (u i).quotientRows.together).map (u i).fullChart) := by
  let k := fun i => (l i).length
  have n := Atom.Probe.count (l := l) (f := fun i => Jobs.cover (u i).N) hl
  have gs := Atom.Probe.entries (l := l) (f := fun i => Jobs.cover (u i).N) hl h.seed.degree
  have out := (h.liftFin k).together (hw.liftFin k) (fun j => (l j.1).get j.2) gs
  apply Word.congr (Atom.Probe.mapTables (l := l)
    (fun i g => (u i).fullChart ((u i).quotientRows.together g)) n out)
  intro i
  dsimp only
  erw [List.map_map]
  rfl

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

