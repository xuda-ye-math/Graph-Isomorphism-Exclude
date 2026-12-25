module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameNode
public import GIReduce.LogSquared.Positions.LightService

@[expose] public section

/-! # Use the actual scalar packets and both internal equalizers in a reached branch -/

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

def savedCells :=
  let packets := installed a.D M h a.s v z (route a.D M h a.s v z src)
  fill a.D a.upper.subtype (a.D.context M) v z a.upper.subtype_injective h a.sources
    a.sources_top (inputs a.D M a.s v z packets) (onAmbient a.D h a.s)

def scalarBranches : a.BranchAnswers :=
  a.corrected M h main b v z (a.savedCells M h v z src)
    (namesIntersection a.D h a.s) (linearService a.D h main a.s field)

theorem scalar_round :
    (reduceScalar a.D M h main a.s b v z src field).answer =
      a.round (a.scalarBranches M h main b v z src field) := rfl

variable (solver : ProductSolver a.D M v r) [DecidableEq F] (aux : GI.Auxiliary.Solver.{0,0} F)

def weightedBranches : a.BranchAnswers :=
  a.scalarBranches M h main b v z (twoServices a.D M h a.s v z solver
    (weightedService a.D M h a.s b v z solver field aux)) field

theorem weighted_round :
    (fromWeighted a.D M h main a.s b v z solver field aux).answer =
      a.round (a.weightedBranches M h main b v z field solver aux) := rfl

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
