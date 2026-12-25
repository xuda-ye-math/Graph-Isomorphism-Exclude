module

public import Isomorphism.SingleExponential.Auxiliary.Components.Packet
public import GIMachine.Quartic.Affine.Nonunit.Table

@[expose] public section

/-!
# Dimensions and ambient multiplication from an entry

The source supplies the number of ambient columns. Each subspace
matrix supplies its own row count, including a zero row count.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

namespace Read

variable {α : Type} {Γ : Formula.Context α} {e : α → Entry} (h : Read Γ e)

include h

theorem width : Num Γ (fun i => (e i).ambient.1) :=
  (Elimination.width (cs := fun i => (e i).columns) (x := fun i => (e i).x.val)
    h.source).congr fun i => Affine.Radical.basisTests_length (e i).ambient.2

theorem algebra : Nonunit.Visible Γ (fun i => (e i).ambient.2) :=
  Nonunit.of_table _ h.prime h.width h.table

theorem dimension : Num Γ (fun i => (e i).dimension) :=
  (Elimination.count (cs := fun i => (e i).columns) (xs := fun i => (e i).vRows)
    h.space).congr fun i => by
      rw [Entry.vRows,List.length_map,List.length_finRange]
      rfl

theorem right_size : Num Γ (fun i => (e i).uBasis.1) :=
  (Elimination.count (cs := fun i => (e i).columns) (xs := fun i => (e i).uRows)
    h.right).congr fun i => by rw [Entry.uRows,List.length_map,List.length_finRange]

theorem left_size : Num Γ (fun i => (e i).lBasis.1) :=
  (Elimination.count (cs := fun i => (e i).columns) (xs := fun i => (e i).lRows)
    h.left).congr fun i => by rw [Entry.lRows,List.length_map,List.length_finRange]

theorem first_size : Num Γ (fun i => (e i).aBasis.1) :=
  (Elimination.count (cs := fun i => (e i).columns) (xs := fun i => (e i).aRows)
    h.first).congr fun i => by rw [Entry.aRows,List.length_map,List.length_finRange]

theorem second_size : Num Γ (fun i => (e i).bBasis.1) :=
  (Elimination.count (cs := fun i => (e i).columns) (xs := fun i => (e i).bRows)
    h.second).congr fun i => by rw [Entry.bRows,List.length_map,List.length_finRange]

end Read
end GI.RAM.Auxiliary.SingleExponential.Components
