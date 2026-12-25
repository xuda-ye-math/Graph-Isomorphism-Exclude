module

public import Isomorphism.LogSquared.CoordinateRAM.PointNamePackets
public import Isomorphism.LogSquared.CoordinateRAM.PointBranchResult

@[expose] public section

/-! # The planned round returns the identical weighted scalar answer -/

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

variable (a : PointBoard) [Fintype a.I]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel a.A F V) {r n : ℕ} (h : LinearLayout a.A a.w a.u r a.p) (main : CFSG)
    (b : Basis (Fin n) F V) (v z : V)

variable (src : Source a.D M h a.s v z)
    [Finite F] {p e : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (field : Basis (Fin e) (ZMod p) F)


def scalarPlan : a.BranchPlan r :=
  a.plan M h main b v z (a.savedCells M h v z src) (linearService a.D h main a.s field)

theorem scalar_plan :
    (reduceScalar a.D M h main a.s b v z src field).answer =
      (a.scalarPlan M h main b v z src field).result := by
  rw [a.scalar_round]
  exact congrArg a.round (a.plan_matches M h main b v z (a.savedCells M h v z src)
    (linearService a.D h main a.s field)).symm

variable (solver : ProductSolver a.D M v r) [DecidableEq F] (aux : GI.Auxiliary.Solver.{0,0} F)

def weightedPlan : a.BranchPlan r :=
  a.scalarPlan M h main b v z (twoServices a.D M h a.s v z solver
    (weightedService a.D M h a.s b v z solver field aux)) field

theorem weighted_plan :
    (fromWeighted a.D M h main a.s b v z solver field aux).answer =
      (a.weightedPlan M h main b v z field solver aux).result :=
  a.scalar_plan M h main b v z _ field

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
