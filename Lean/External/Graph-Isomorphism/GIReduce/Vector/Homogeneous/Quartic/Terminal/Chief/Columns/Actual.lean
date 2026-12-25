module

public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Based
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Order

@[expose] public section

/-!
# One ordered table for both callers

The chief series specifies the field basis, the line labels, the order
of the moving factors and the projected quotient bases. The group bound
of a direct caller does not enter those choices. A relative caller can
use exactly the same table, with its proof of kernel inclusion.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates GI.FiniteAlgebra Decompose.Effective
open Join.Quartic

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} [DecidableEq P] (C : N.Chief)

variable (hd : 5 ≤ d) (main : GI.CFSG.Factors)

def actualTable :
    Coordinate.LocalTable N (20282 * GI.Bound.CurrentTop.eta d) N.dimension :=
  letI := C.nontrivial
  (C.basedTable C.activeRows C.activeRows_spec hd main).val

theorem actualTable_fixed :
    N.action.left.ker ≤ (C.actualTable hd main).plan.chart.labels.toPerm.ker :=
  letI := C.nontrivial
  (C.basedTable C.activeRows C.activeRows_spec hd main).property

theorem actual_count :
    (C.actualTable hd main).plan.chart.count = C.lineRows.length := rfl

variable [Nontrivial N.V]

theorem actual_perm :
    (C.actualTable hd main).plan.chart.labels.toPerm = C.columnChart.labels.toPerm :=
  C.based_perm C.activeRows C.activeRows_spec hd main

theorem actual_matrix (x : N.VectorPair) (i j : Fin C.lineRows.length) :
    (C.actualTable hd main).engine.matrix x i j =
      (C.displayedTable hd main (C.basedData C.activeRows C.activeRows_spec)).val.engine.matrix x
        (C.indexedOrder i) (C.indexedOrder j) :=
  C.based_matrix C.activeRows C.activeRows_spec hd main x i j

end GI.Vector.Affine.Frame.Chief
