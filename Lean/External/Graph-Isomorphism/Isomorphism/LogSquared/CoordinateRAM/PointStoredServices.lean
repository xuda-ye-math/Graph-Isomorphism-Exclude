module

public import Isomorphism.LogSquared.CoordinateRAM.PointSamePrime
public import Isomorphism.LogSquared.CoordinateRAM.PointStoredPlan

@[expose] public section

/-! # Specialize the stored table to the weighted and heavy services -/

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

open GI.LogSquared.Models
open GI.LogSquared.Positions.Mixed
variable (c : CoverFacts) (f : PolarFacts)
    [Fact a.p.Prime] [Finite F] [DecidableEq F] [Algebra (ZMod a.p) F]
    {e : ℕ} (field : Basis (Fin e) (ZMod a.p) F)


def installedStore : BranchPlan.Stored (a.installedPlan M h main b v z c f field) where
  F := F
  V := V
  model := M
  left := v
  right := z
  src := twoServices a.D M h a.s v z (heavyService a.D h M b main c f v)
    (weightedService a.D M h a.s b v z (heavyService a.D h M b main c f v) field
      (SpanField.extend field (GI.SingleExponential.installedSolver a.p)))
  exactTable _ := rfl

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
