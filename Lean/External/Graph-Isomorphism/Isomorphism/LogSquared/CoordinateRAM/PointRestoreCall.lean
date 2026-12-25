module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreDisplay
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreWire
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Solver
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-! # The expanded solvable request has the original trial numbering -/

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
    [Fact a.p.Prime] [Finite F] [Algebra (ZMod a.p) F]
    {e : ℕ} (field : Basis (Fin e) (ZMod a.p) F)


abbrev call (g : branch z) : LinearRAM.Job :=
  let q := request a h main z M b v w t g
  let d := GI.FiniteAlgebra.Coordinates.readBasis field
  let A := GI.FiniteAlgebra.Coordinates.readBasis q.basis
  { p := a.p
    P := a.D.lifted.Point
    N := q.frame d A
    n := a.points.length
    e := a.ordered.symm
    order := pointRanks a
    request := q.task d A }

abbrev innerPerm := (act a.stabilizerAction z).comp (selected a h main z).T.subtype

theorem call_act (g : branch z) :
    (call a h main z M b v w t field g).act = innerPerm a h main z := rfl

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
