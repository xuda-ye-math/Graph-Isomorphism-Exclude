module

public import GIReduce.LogSquared.Coordinates.ProjectedBasis

@[expose] public section

/-!
# The ordered projected basis on the refined family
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


theorem finite_slot : Module.Finite N.powerBase.K ((joined C c main).W a) :=
  Module.Finite.of_surjective ((joined C c main).q a) ((joined C c main).onto a)

def basisAt :
    Basis (Fin (finrank N.powerBase.K ((joined C c main).W a)))
      N.powerBase.K ((joined C c main).W a) :=
  displayedBasis C c main a

end Native
end

end GI.LogSquared.Coordinates
