module

public import Isomorphism.First.Quartic.Ordinary.RowTwin.Data
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Measured
public import Isomorphism.First.Quartic.Ordinary.RowReturn.Read

@[expose] public section

/-!
# The diagonal and both point permutations of a measured comparison

The right point permutation is the inverse of the offset, including
the identity convention used when filtering a raw correlation fails.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Measured

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic.Focus

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
    (h : Measured Γ x) (o : Affine.Height.Operations)
include h o

theorem diagonal : PairData Γ (fun i => (x i).s.diagonal (x i).w) :=
  Panel.Known.diagonal (p := fun i => (x i).panel)
    (fun i => (x i).s.left (x i).w) (fun i => (x i).s.right (x i).w)
    (h.left o) (h.right o) (h.panel o)

theorem offset : Scan.Table Γ (fun i => ((x i).s.offsetAction (x i).w)⁻¹) :=
  ((visible_marks o).mark h.data h.top h.scale h.pointwise
    (fun i => ((x i).s.offset (x i).w).val) h.data.offset).inv (h.count o)

end GI.Quartic.OrdinaryRAM.Regular.Rows.Measured

