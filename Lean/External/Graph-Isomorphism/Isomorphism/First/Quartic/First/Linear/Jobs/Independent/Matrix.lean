module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Select
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Solution

@[expose] public section

/-!
# Computing independent actions over the prime field

An independent action has a nonzero intertwiner on the original
space. The solver fixes one using the displayed order of all tests.
The scalar relating this output to the tensor construction need
never be computed.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates.Independent
open GI.RAM.First.Quartic.Inflation.Affine

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]
    (w : Route C.activePerm)

def independentMatrix : End (ZMod p) N.V := Intertwiner.solve N.coords (C.independentPairs w)

theorem independentMatrix_solves : C.independentEquations w (C.independentMatrix w) :=
  (C.independentEquations_iff w _).mpr (Intertwiner.solve_spec N.coords (C.independentPairs w)).1

theorem independentMatrix_nonzero : C.independentMatrix w ≠ 0 := by
  let _ := C.nontrivial
  obtain ⟨T,ht,h⟩ := C.independent_nonzero w
  exact (Intertwiner.solve_spec N.coords (C.independentPairs w)).2.mpr
    ⟨T,ht,(C.independentEquations_iff w T).mp h⟩

theorem independentMatrix_proportional :
    let _ := C.nontrivial
    ∃ c : N.powerBase.Kˣ, ∀ v, C.independentMatrix w v =
      (c : N.powerBase.K) • C.independentLift w v := by
  let _ := C.nontrivial
  exact C.independent_proportional w _ (C.independentMatrix_nonzero w)
    (C.independentMatrix_solves w)

end GI.Vector.Affine.Frame.Chief
