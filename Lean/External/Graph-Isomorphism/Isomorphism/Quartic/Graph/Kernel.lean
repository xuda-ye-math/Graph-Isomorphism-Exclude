module

public import Isomorphism.Quartic.Graph.Projected
public import Isomorphism.First.Caller.Dispatch.Actual
public import Isomorphism.First.Caller.Layer.Actual
public import Isomorphism.First.Caller.Stage.Program
public import Isomorphism.First.Caller.Meet.Realization
public import Isomorphism.First.Caller.Restrict.Program
public import Isomorphism.First.Caller.Resolve.Actual
public import Isomorphism.First.Caller.Adjusted.Wrapper

@[expose] public section

/-!
# The projected block from an adjusted stabilizer calculation

Each orbit is restricted, split into layers and traversed by the ordered
matrix sweep. The short and listed cases, the two coordinate changes
around a long case and compression of every request are fixed programs.
Only the stabilizer calculation is supplied in the table block.
-/

noncomputable section

namespace GI.Quartic.Table

open GI.Graph.FirstPlans GI.Graph.FirstPlans.Frame GI.Tables GI.RAM

def levelCode (adjusted : Block) : Block :=
  Layers.hierarchy 40 (First.Stage.program 40 First.Stage.extract
    (Layers.dispatch 40 10 (Layers.AdjustedBlock.program 40 adjusted)))

def rawCode (adjusted : Block) : Block :=
  Orbits.program 40 First.Seed.solver
    (.seq (.basic (First.relocate 0 74 (Orbits.restriction.program 104))) (levelCode adjusted))
    (First.Meet.engine 40).code

def kernelCode (k : ℕ) (adjusted : Block) : Block :=
  (rawCode adjusted).substitute (Resolve.adapter First.Compress.routine k)

variable {k : ℕ} {r : Rates} {M : Orbits.Services r 10} (hk : 65 ≤ k)
    (correct : ∀ d hd, (M d hd).Correct) (X : Layers.AdjustedBlock 40 k M)

def levels : Orbits.Levels 40 k M :=
  Layers.levels Layers.setup (Layers.stage (Layers.fromResidual hk correct X.residual)) correct

theorem levels_code : (levels hk correct X).code = levelCode X.code := by
  change Layers.hierarchy 40 (Layers.stage (Layers.fromResidual hk correct X.residual)).code = _
  rw [Layers.stage_program]
  rfl

def raw : Resolve.RawKernel 40 k (Orbits.reductions M) :=
  Orbits.assemble Orbits.restriction (levels hk correct X) (Orbits.Meet.build 40 k r (by omega))

theorem raw_code : (raw hk correct X).code = rawCode X.code := by
  rw [raw, Orbits.assemble_code, levels_code]
  rfl

def kernel : Frame.Kernel 40 k (Orbits.reductions M) := (raw hk correct X).actual

theorem kernel_code : (kernel hk correct X).code = kernelCode k X.code := by
  change (raw hk correct X).code.substitute (Resolve.adapter First.Compress.routine k) = _
  rw [raw_code]
  rfl

end GI.Quartic.Table
