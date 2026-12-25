module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Based

@[expose] public section

/-!
# The specific label read by the unreordered solver

An installed index first goes through the chosen row order and then
through the family's original numbering. Keeping this composite in the
type of the basis lets the solver use its own module without a cast.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates GI.FiniteAlgebra Decompose.Effective
open Join.Quartic

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} [Nontrivial N.V] (C : N.Chief)

abbrev solverLabel (r : Fin C.lineRows.length) : C.indexedFamily.I :=
  C.indexedFamily.numbering (C.indexedOrder r)

theorem solverLabel_eq (r : Fin C.lineRows.length) :
    C.solverLabel r = C.indexedLabel r :=
  C.indexedFamily.numbering.apply_symm_apply _

theorem solver_block (r : Fin C.lineRows.length) :
    (C.columns (C.solverLabel r)).block = C.diagonal r := by
  rw [C.solverLabel_eq]
  exact C.block_diagonal r

end GI.Vector.Affine.Frame.Chief
