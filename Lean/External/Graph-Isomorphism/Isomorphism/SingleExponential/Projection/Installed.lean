module

public import Isomorphism.SingleExponential.Projection.Synchronization
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.PencilRead
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencil.Render

@[expose] public section

/-!
# Installing the component comparison at a fixed rate

The internal exponent controls the number of calls in a retained batch.
It is absolute and is fixed independently of the graph order, the degree
and the classification premise. Both kinds of pencil comparisons operate
on their own displayed fibers.
-/

noncomputable section
set_option autoImplicit false

namespace GI.SingleExponential

open GI.RAM.Auxiliary.SingleExponential
open GI.RAM.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization (largeLevelC)

def batchRate : ℕ := 10 * largeLevelC + 8017

theorem rate : 10 * largeLevelC + 14 ≤ batchRate := by decide

def installedEngine : Double.Site.Prepared.Reduction.Engine batchRate :=
  pencilEngine rate (Part.pencils (C := largeLevelC) (c := batchRate) le_rfl) Arrows.pencilProgram

theorem installedEngine_renders : installedEngine.Renders :=
  pencilEngine_renders rate _ _
    (Part.pencils_renders (C := largeLevelC) (c := batchRate) le_rfl) Arrows.pencilRead

def installedSolver : Solver :=
  fromComponents (by decide : 2 ≤ batchRate) installedEngine

theorem installedSolver_physical : Physical installedSolver :=
  physical_components _ _ installedEngine_renders

end GI.SingleExponential
