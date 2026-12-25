module

public import GIReduce.LogSquared.Coordinates.NativeBranch
public import GIReduce.LogSquared.Coordinates.RowProjective

@[expose] public section

/-!
# A lifted line coset on the genuine branch group
-/

set_option autoImplicit false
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

variable [Fintype (Whole C c main (orbits C))] {n : ℕ}
    (hs : listGroup (generatorsAt C c main a n) = cut C c main a)

variable (T : Extension C c main a hs) (D : atlasAt C c main a hs) {b : ℕ}

def lineAt (ans : Replies C c main a hs T D b) (v z : (joined C c main).W a) :
    Dispatch.Result (LineCorrection.lines
      (((joined C c main).fixed a).comap (branchGroup C c main a).subtype) v z) 0 b :=
  let _ := C.fieldEquality
  (original C c main a).lineResult c main (orbits C) _ hs D T.model
    ((joined C c main).fixed a) T.factor T.basis v z (ans v z)

theorem branch_answer (ans : Replies C c main a hs T D b) (v z : (joined C c main).W a) :
    let _ := C.fieldEquality
    (branch C c main a hs T D ans v z).answer =
      (LineCorrection.recover
        (((joined C c main).fixed a).comap (branchGroup C c main a).subtype) T.basis
        ((N.domain.restrict (original C c main a).group).restrict (cut C c main a))
        C.scalarBasis v z (lineAt C c main a hs T D ans v z)).answer := by
  let _ := C.fieldEquality
  exact (original C c main a).exactBranch_answer c main (orbits C) _ hs D T.model
    ((joined C c main).fixed a) T.factor T.basis C.scalarBasis v z (ans v z)

end Native
end
end GI.LogSquared.Coordinates
