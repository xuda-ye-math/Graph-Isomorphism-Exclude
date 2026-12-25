module

public import Isomorphism.LogSquared.CoordinateRAM.PointBranchWeighted
public import Isomorphism.LogSquared.SamePrime

@[expose] public section

/-! # Install both scalar services in the plan and preserve the exact reply -/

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

def installedPlan : a.BranchPlan r :=
  a.weightedPlan M h main b v z field (heavyService a.D h M b main c f v)
    (SpanField.extend field (GI.SingleExponential.installedSolver a.p))

theorem installed_plan :
    (samePrime a.D h M b main c f a.s v z field).answer =
      (a.installedPlan M h main b v z c f field).result :=
  a.weighted_plan M h main b v z field (heavyService a.D h M b main c f v)
    (SpanField.extend field (GI.SingleExponential.installedSolver a.p))

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
