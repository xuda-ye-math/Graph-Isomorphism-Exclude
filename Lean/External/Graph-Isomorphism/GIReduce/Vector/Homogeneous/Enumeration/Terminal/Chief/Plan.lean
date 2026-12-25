module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Order
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Display

@[expose] public section

/-!
# Installed mixed chart on a homogeneous frame

The chart setup and one complete local evaluation each constitute
one installed calculation. Their internal mixed, scalar and column
work stays in the machine implementation. The outer chart traversal
is charged by the shared traversal bound.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Enumeration GI.Vector.Affine.Frame.Coordinate

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (hd : 5 ≤ d) (main : GI.CFSG.Factors)

section

variable [Nontrivial N.V]

def mixedPlan : Chart.Plan N (cellLimit 1 d N.dimension) where
  chart := C.jointChart main
  setup := 1
  limit := by rw [cellLimit,pow_one]; exact Nat.mul_pos (work_pos d) (Nat.succ_pos _)
  localSolve x i := (show C.AtomRow from ⟨main,i⟩).entry hd x

def orderedPlan : Chart.Plan N (cellLimit 1 d N.dimension) where
  chart := C.orderedChart main
  setup := (C.mixedPlan hd main).setup
  limit := (C.mixedPlan hd main).limit
  localSolve x i := (C.jointChart main).reorderedLocal (C.jointOrder main) x i
    ((C.mixedPlan hd main).localSolve x (C.jointOrder main i))

end

instance mixedCells : GI.Enumeration.Cells 1 where
  solve D hd main :=
    letI := D.nontrivial
    ⟨D.orderedPlan hd main,D.ordered_relative main⟩

variable [Nontrivial N.V]

theorem enumeration_count :
    (C.enumerationTable hd main).chart.count = (C.jointRows main).length := rfl

theorem enumeration_perm :
    (C.enumerationTable hd main).chart.labels.toPerm = (C.orderedChart main).labels.toPerm := rfl

set_option maxHeartbeats 800000 in
theorem enumeration_matrix (x : N.VectorPair) (i j : Fin (C.jointRows main).length) :
    (C.enumerationTable hd main).matrix x i j =
      ((C.jointChart main).solve x (C.jointOrder main i) (C.jointOrder main j)
        (C.mixedPlan hd main).localSolve).reply.data :=
  (C.jointChart main).reordered_cell (C.jointOrder main) x i j (C.mixedPlan hd main).localSolve

end GI.Vector.Affine.Frame.Chief

end
