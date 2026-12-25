module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreVisible
public import Isomorphism.LogSquared.CoordinateRAM.PointSamePrime

@[expose] public section

/-! # The installed plan uses the ordered prime-field linear replies -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

variable (a : PointBoard) [Fintype a.I] {r : ℕ}
    (h : LinearLayout a.A a.w a.u r a.p) (main : CFSG)
    (z : GeneratorCoset a.fixedGroup)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel a.A F V) {n : ℕ}
    (b : Basis (Fin n) F V) (v w : V) (t : a.upper)

open GI.LogSquared.Models GI.LogSquared.Positions.Mixed
variable (c : CoverFacts) (f : PolarFacts)
    [Fact a.p.Prime] [Finite F] [DecidableEq F] [Algebra (ZMod a.p) F]
    {e : ℕ} (field : Basis (Fin e) (ZMod a.p) F)

abbrev linearResult := result a h main z M b v w t (linearService a.D h main a.s field)

theorem installed :
    (a.installedPlan M h main b v w c f field).correction t z =
      finish (branch z).subtype z.rep
        (retain (points a z).ρ (points a z).points
          (restore (kernelRows a (r := r) z) (selected a h main z).T (tails a h main z)
            (linearResult a h main z M b v w t field))) := by
  unfold PointBoard.installedPlan PointBoard.weightedPlan PointBoard.scalarPlan
  exact exact_result a h main z M b v w t (linearService a.D h main a.s field) _

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
