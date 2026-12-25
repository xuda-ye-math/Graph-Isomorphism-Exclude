module

public import Isomorphism.LogSquared.LightRAM.Jobs
public import Isomorphism.LogSquared.LightRAM.RowMotion
public import Isomorphism.LogSquared.LightRAM.RowCanonical

@[expose] public section

/-! # Identify the canonical coefficient basis of each retained task -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches.Context.Corrections

namespace Win

variable (w : Win)

abbrev issue (q : w.b.taskType) : w.b.x.N.Vector w.b.roll w.b.i :=
  w.b.E.issue w.b.trimMap w.b.source w.target rfl
    (w.b.family.commutes w.b.I (w.b.roll.atRow_mem w.b.i)) q

theorem valid (q : w.b.taskType) : w.b.x.N.Valid w.b.roll w.b.i (w.issue q) :=
  smaller_local w.b.roll w.b.x.N.D w.b.x.N.hc w.b.x.N.x w.b.i _ rfl

variable (r : w.b.rowType)

abbrev signed := signs (w.residual r)
abbrev seed := w.b.E.seeds (w.residual r) w.b.induced
abbrev terms := w.b.E.saturated (w.residual r) w.b.induced (Coordinates.fromBasis w.b.slotBasis)
abbrev retainedRows := canonicalBasisRows (w.terms r) w.b.slotBasis

theorem span : rowSpan (w.b.x.B.F) (w.terms r) =
    (w.b.E.testAlgebra (GI.Position.BudgetTest.effective w.b.testMap r)).toSubmodule := by
  let : FiniteDimensional (w.b.x.B.F)
      (RowEnd (w.b.x.B.F) (w.b.x.N.D.orbitSpan (w.b.x.N.A.complement w.b.I) w.b.x.N.x)) :=
    Module.Finite.of_basis w.b.slotBasis
  have he := w.b.E.saturated_span (w.residual r) w.b.induced
    (inducedRows_span w.b.x.N.a w.b.x.N.b w.b.rs w.b.spans) (Coordinates.fromBasis w.b.slotBasis)
  exact he.trans (congrArg (fun l => (w.b.E.testAlgebra l).toSubmodule) (w.presented r))

def coeffBasis :=
  explicitBasis w.b.slotBasis _ (w.terms r) (w.span r)

theorem coeffAt (j : Fin (w.coeffBasis r).1) :
    ((w.coeffBasis r).2 j).val = (w.retainedRows r).get j :=
  rowsBasis_apply (w.retainedRows r)
    ((canonical_correct (w.terms r) w.b.slotBasis).2.1.trans (w.span r))
    (canonical_correct (w.terms r) w.b.slotBasis).2.2 j

theorem standard (q : w.b.taskType) :
    w.coeffBasis q.1 = w.b.x.N.canonical w.b.roll w.b.i (w.issue q) :=
  explicitBasis_eq w.b.slotBasis _ _ _

end Win

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
