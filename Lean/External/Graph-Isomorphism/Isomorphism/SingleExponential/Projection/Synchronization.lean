module

public import Isomorphism.SingleExponential.Projection.Components
public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Nonuniform
public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Uniform.Solver
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Render
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Solver
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.FiberRead
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.RadicalTables

@[expose] public section

/-!
# Installing the synchronization scan in the graph algorithm

The two path cases, radical transport, table scheduling and the
level scan are fixed here. The two remaining components compare
operator spaces, on a small root and on the fiber of a large level.
The exponent controlling the internal batches is independent of
the input graph.
-/

noncomputable section
set_option autoImplicit false

namespace GI.SingleExponential

open GI.RAM.Auxiliary.SingleExponential
open GI.RAM.Auxiliary.SingleExponential.Components
open GI.RAM.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Components.Synchronization (largeLevelC)

variable {c : ℕ} (hc : 10 * largeLevelC + 14 ≤ c)
    (small : Part.Pencils c largeLevelC) (large : Arrows.PencilProgram)

theorem atLeast32 (hc : 10 * largeLevelC + 14 ≤ c) : 32 ≤ c :=
  le_trans (by decide) hc

def synchronization : Part.Synchronize c :=
  Part.synchronize (Part.SmallFailed.fromPencils hc small)
    (Part.thinFailed (Arrows.fromPencil large) (atLeast32 hc))

variable (hs : small.Renders) (hl : large.Renders)
include hs hl

theorem synchronization_renders :
    Part.Synchronize.Renders (synchronization hc small large) :=
  Part.synchronize_renders _ _ (Part.SmallFailed.fromPencils_renders hc hs)
    (Part.thinFailed_renders _ (Arrows.fromPencil_renders large hl) (atLeast32 hc))

omit hs hl in
def pencilEngine : Double.Site.Prepared.Reduction.Engine c :=
  Part.engine (synchronization hc small large) SmallTable.solver
    ((by decide : 2 ≤ 32).trans (atLeast32 hc)) (Part.pathsWith uniform nonuniformCase)

theorem pencilEngine_renders : (pencilEngine hc small large).Renders :=
  Part.renders _ (synchronization_renders hc small large hs hl) SmallTable.solver _
    _ (Part.pathsWith_renders uniform nonuniformCase)

omit hs hl in
def pencilSolver : Solver :=
  fromComponents ((by decide : 2 ≤ 32).trans (atLeast32 hc)) (pencilEngine hc small large)

theorem pencilSolver_physical : Physical (pencilSolver hc small large) :=
  physical_components _ _ (pencilEngine_renders hc small large hs hl)

include hc in
theorem of_pencils (h : GI.CFSG) : UniformSingleExponentialGI :=
  of_physical_auxiliary h.factors _ (pencilSolver_physical hc small large hs hl)

end GI.SingleExponential
