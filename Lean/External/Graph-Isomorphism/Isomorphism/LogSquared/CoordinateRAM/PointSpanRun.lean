module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanResolve
public import Isomorphism.LogSquared.CoordinateRAM.PointSpanAux

@[expose] public section

/-! # Identify the substituted heavy-product execution without expanding its query tree -/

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
variable (u : Stored d) (solver : ProductSolver a.D u.model u.left r)

abbrev restored (z : a.D.lifted.ambient) :=
  restoreSpan a.D (space u) (l.initialSpace u) (l.finalSpace u)
    z (solver l.k (backSpan a.D (space u) (l.finalSpace u) z))

theorem program_eq :
    (atSite a.D u.model d.layout a.s u.left u.right l.t l.k l.j l.q).run (solver l.k) =
      (l.corePlan u).run (l.restored u solver) :=
  resolvedProducts a.D d.layout a.s l.k (space u) (l.initialSpace u)
    (l.finalSpace u) l.spanMove (solver l.k)

theorem planned_eq :
    ((atSite a.D u.model d.layout a.s u.left u.right l.t l.k l.j l.q).run (solver l.k)).answer =
    l.assemble (fun g => (l.restored u solver (g.val * l.spanMove)).answer) :=
  (congrArg (fun v => v.answer) (l.program_eq u solver)).trans
    (l.core_run u (l.restored u solver))

end Reached
end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
