module

public import Isomorphism.LogSquared.CoordinateRAM.PointTensorBasis

@[expose] public section

/-! # The stabilizer action descends through every displayed choice of section -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.LogSquared.Models GI.Vector.Coordinates
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    [Nontrivial N.V] [DecidableEq P] (C : N.Chief) (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)

theorem descend (g : (joined C c main).labels.stabilizer a) (z : N.Fourth) :
    (joinedColumns C c main a).q (N.fourthAction.act g.val z) =
      ((joined C c main).fixed a).act g ((joinedColumns C c main a).q z) := by
  exact (congrArg ((joined C c main).q a) (N.fourthExtension_act g.val z)).trans
    ((joined C c main).fixed_eq g (N.fourthExtension z)).symm

theorem action (s : (joinedColumns C c main a).Split)
    (g : (joined C c main).labels.stabilizer a) (v : (joined C c main).W a) :
    s.columns.q (N.fourthAction.act g.val (s.columns.inc v)) =
      ((joined C c main).fixed a).act g v :=
  (descend C c main a g (s.columns.inc v)).trans
    (congrArg (((joined C c main).fixed a).act g) (s.columns.same v))

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
