module

public import Isomorphism.SingleExponential.Auxiliary.SmallTable.Install
public import GIMachine.First.Adjusted.Columns
public import GIMachine.First.Direct.Extension.Columns

@[expose] public section

/-!
# Preparing the normalized table and its ordered row restrictions

Compress the two generator columns together and shorten each cell in
the faithful action. Roster construction and table lookups then operate
on that one packet, also in a context extended by further row indices.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Tables
open GI.Tables.SingleExponential

open GI.Quartic.TableRAM GI.Quartic.TableRAM.Primitive
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.RAM.ShortRead
open GI.Tables.Fixed GI.Tables.Label

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {q : α → Problem} (h : Visible Γ q)

include h

theorem columns : Scan.Batch Γ (fun i =>
    (q i).base.gens.map ((q i).base.action.prod (q i).t.action.toPerm)) := by
  have both := First.Direct.Extension.paired (fun i => (q i).gens)
    (fun i => (q i).u) (fun i => (q i).t.action.toPerm)
    h.degree h.rows h.labels h.action
  exact Adjusted.reduced_word
    (fun i => Adjusted.of_scope (q i).scope (q i).t.action)
    (h.degree.put.append (h.rows.put.append both))

theorem shortened : PermList Γ (fun i => (q i).base.gens.map (q i).base.action) := by
  apply Word.congr (First.Direct.Extension.left h.degree h.rows h.columns)
  intro i
  apply congrArg (Codec.permutation _).list.put
  exact List.map_map

variable (hs : ∀ i, 1 ≤ (q i).s)

theorem home : Labelled.Subsets.Data Γ (fun i => (q i).place (hs i)) :=
  ⟨h.degree,h.shortened,(First.Quartic.LabelCells.start_word h.degree h.labels).congr
    (fun i => (First.Quartic.LabelCells.start_eq (q i).number).symm)⟩

theorem grid : Word Γ (fun i => ((q i).place (hs i)).grid (q i).normalized) := by
  apply Labelled.Clusters.grid_word (p := fun i => (q i).place (hs i))
    h.rows (fun i => (q i).normalized)
  intro β Δ e inc a b ha hb
  exact shrinkWord (fun i => (q (e i)).number)
    (fun i => (q (e i)).t.cell (a i) (b i)) (h.degree.weaken inc) (h.cells inc a b ha hb)

include hs

theorem packet : Word Γ (fun i => (q i).packet.encode) :=
  h.degree.put.append (h.rows.put.append (Word.append h.columns (h.grid hs)))

variable (j : ∀ i, (q i).Index) (hj : Num Γ (fun i => (j i).val))

include hj in
theorem slice : Word Γ (fun i => ((q i).part (j i)).encode) := by
  let y := fun i => First.Affine.Upper.Slice.ofCells (q i).base (q i).t.action
    (q i).normalized (j i)
  exact (First.Affine.Upper.Slice.word (y := y) (h.packet hs) hj).congr
    (fun i => First.Affine.Upper.Slice.output_eq (q i).base (q i).t.action
      (q i).normalized (j i))

end Visible

end GI.RAM.Auxiliary.SingleExponential.SmallTable
