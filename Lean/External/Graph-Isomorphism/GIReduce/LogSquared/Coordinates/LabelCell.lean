module

public import GIReduce.LogSquared.Coordinates.GenuineRow

@[expose] public section

/-! # The exact ordered cell needs only the displayed source label -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Affine
open GI.Vector.Affine.Frame
attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d b m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F))

namespace GenuineRow

variable (S : Solver A b) (e : Fin m ≃ Fin (Fintype.card A.I)) (x : N.VectorPair)

abbrev ordered := Ordered.input (MatchTable.input A x (localCalls A S)) e

theorem cell (i j : Fin m) (a : A.I) (ha : A.numbering (e i) = a) :
    (ordered A S e x).cell i j =
      (Ordered.mover (ordered A S e x).action N.gens i j).bind
        (fun g => (Coordinate.compress N (moved A S x a g)).data) := by
  refine (ordered_cell A x (localCalls A S) e i j).trans ?_
  subst a
  exact congrArg (Option.bind (Ordered.mover (ordered A S e x).action N.gens i j))
    (funext fun g => congrArg (fun r => (Coordinate.compress N r).data) (cancel A S x _ g))

end GenuineRow

end GI.LogSquared.Coordinates.Native
end
