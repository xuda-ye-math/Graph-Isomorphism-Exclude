module

public import GIReduce.LogSquared.Coordinates.NativeAt
public import GIReduce.LogSquared.Coordinates.OrderedBasis

@[expose] public section

/-!
# The fixed column order of the projected tensor basis
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)

open GI.Vector.Source GI.Position.Batches
variable (a : (joined C c main).I)




def displayedBasis :
    Basis (Fin (finrank N.powerBase.K ((joined C c main).W a)))
      N.powerBase.K ((joined C c main).W a) :=
  Pivots.ordered _ (Pivots.projected_spans (N.ambientBasis.baseChange N.powerBase.K)
    ((joined C c main).q a) ((joined C c main).onto a))

theorem scanned_length :
    (Pivots.projected (N.ambientBasis.baseChange N.powerBase.K)
      ((joined C c main).q a)).length = N.action.weight ^ 4 := by
  rw [Pivots.projected_length]
  have he := finrank_eq_card_basis (N.ambientBasis.baseChange N.powerBase.K)
  rw [original_dimension C,Fintype.card_fin] at he
  exact congrArg (· ^ 4) he.symm

end Native
end

end GI.LogSquared.Coordinates
