module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixNative
public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixSolver

@[expose] public section

/-! # Identify the exact data of the prefix solver after child materialization -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

open GI.LogSquared.Positions.Mixed
namespace Reached

variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    {l : Reached d} {u : Stored d} (b : l.Hit u)

namespace Hit

abbrev tickets := queries a.D (space u) u.left l.k b.gens b.top

abbrev recorded :=
  let _ : DecidableEq (globalHeavy a.D).Frame := frameEq a.D
  (Prefix.materialize b.tickets).run b.light

theorem recorded_eq (i : Ticket a.D (space u) u.left l.k) (hi : i ∈ b.tickets) :
    b.recorded i = b.light i := by
  let _ : DecidableEq (globalHeavy a.D).Frame := frameEq a.D
  exact Prefix.materialize_run b.tickets b.light hi

abbrev rows := GI.LogSquared.Positions.Mixed.Chart.data a.D a.embedFixed (space u)
  u.left l.k b.gens b.top (fun t v => b.recorded (t,v))

theorem result_eq :
    let _ : DecidableEq (atBatch a.D (space u) u.left l.k).Frame := frameEq a.D
    b.result = (Prefix.solve (atBatch a.D (space u) u.left l.k) b.rows (4*r)).run
      (onProduct a.D a.embedFixed (space u) u.left l.k d.layout a.s) := by
  unfold result GI.LogSquared.Positions.Mixed.Chart.prepare
  dsimp only
  rw [Query.run_bind,Query.run]
  rfl

end Hit
end Reached
end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
