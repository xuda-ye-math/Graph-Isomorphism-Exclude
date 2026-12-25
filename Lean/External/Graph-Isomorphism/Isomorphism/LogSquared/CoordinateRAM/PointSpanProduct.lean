module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanAssemble

@[expose] public section

/-! # Recover the exact span answer from the ordered product requests -/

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

abbrev initialSpace := spaceAt a.D (space u) u.left l.k
abbrev finalSpace := targetSpace a.D (space u) u.right l.t.val l.j
abbrev spanMove := a.embedFixed l.q.rep * l.t.val

abbrev requestAt (g : l.Batch) := backSpan a.D (space u) (l.finalSpace u) (g.val * l.spanMove)
abbrev productAt (g : l.Batch) := solver l.k (l.requestAt u g)
end Reached

end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
