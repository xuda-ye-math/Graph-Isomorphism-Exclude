module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Model

@[expose] public section

/-!
# Stabilizer generators before and after ordering the labels

Use the original ordered Schreier traversal on the observable row
index. Its list in the ambient group is exactly the list in the
numbering used by the local tensor model.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.FiniteAlgebra.Transport
open Join.Quartic

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} [Nontrivial N.V] (C : N.Chief)
    (r : Fin C.lineRows.length)

abbrev rawGens :=
  (scheme (π := C.activePerm) (C.refined N.powerBase.K) C.indexedLines).labelGens
    C.label_cap (C.indexedOrder r)

theorem rawGens_values :
    (C.rawGens r).map (fun g => g.val) =
      Sift.stabilizerList C.columnChart.labels r N.gens := by
  have h := (C.rawChart.reordered_tests C.indexedOrder r).stabilizerList_eq
  refine Eq.trans ?_ h.symm
  unfold rawGens Decomposition.Scheme.labelGens asMembers
  rw [List.map_map]
  exact (List.attach_map_val (f := id)).trans (List.map_id _)

end GI.Vector.Affine.Frame.Chief
