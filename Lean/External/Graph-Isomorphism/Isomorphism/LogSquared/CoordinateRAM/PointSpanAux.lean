module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanProduct

@[expose] public section

/-! # Evaluate the heavy-core dialogue with the presentation membership test -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.LogSquared.Positions.Mixed
namespace BranchPlan

attribute [local instance] Atlas.rightModule Atlas.rightTower
namespace Reached
variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r} (l : Reached d)
variable (u : Stored d)

abbrev coreReply := (space u).SpanReply (heavyCore a.D) (l.initialSpace u) (l.finalSpace u)
abbrev corePlan := GI.LogSquared.Positions.Mixed.Chart.spanPlan a.D d.layout a.s l.k
  (space u) (l.initialSpace u) (l.finalSpace u) l.spanMove

theorem core_run (v : ∀ z, l.coreReply u z) :
    ((l.corePlan u).run v).answer =
      l.assemble (fun g => (v (g.val * l.spanMove)).answer) := by
  let _ := Finite.of_injective _ l.batchDomain.injective
  unfold corePlan GI.LogSquared.Positions.Mixed.Chart.spanPlan assemble
  with_reducible_and_instances
    exact GI.Position.Batches.Context.auxiliary_run (space u) l.Batch (l.initialSpace u)
      (l.finalSpace u) l.spanMove (heavyCore a.D) (core_le a.D l.k)
      l.memberBatch l.member_ok l.coreMember (core_test a.D l.k) l.coreInput
      (2 ^ (extra * (r^2 + (a.u+2)))) (batchList_top a.D d.layout a.s l.k)
      (core_index a.D d.layout l.k) v

end Reached

end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
