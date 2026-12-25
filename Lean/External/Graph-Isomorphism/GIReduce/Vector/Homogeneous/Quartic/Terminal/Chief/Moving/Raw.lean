module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Generators

@[expose] public section

/-!
# The slot orbits used by a fixed raw label

These names expose the exact orbit data of the local basis model,
with its original stabilizer generators and ordered positions.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates Decompose.Effective

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} [Nontrivial N.V] (C : N.Chief)

open Join.Quartic

variable (r : Fin C.lineRows.length)

abbrev rawStabilizer : Subgroup N.G :=
  (scheme (π := C.activePerm) (C.refined N.powerBase.K) C.indexedLines).stabilizerOver
    C.label_cap (C.indexedOrder r)

theorem rawGens_top : listGroup (C.rawGens r) = ⊤ :=
  (scheme (π := C.activePerm) (C.refined N.powerBase.K) C.indexedLines).labelGens_top
    C.label_cap (C.indexedOrder r)

variable [DecidableEq P]

abbrev rawOrbit : SlotOrbit (C.activePerm.comp (C.rawStabilizer r).subtype) :=
  SlotOrbit.scan _ (C.rawGens r) (C.rawGens_top r) C.activeRows C.activeRows_spec.full

end GI.Vector.Affine.Frame.Chief

