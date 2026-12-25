module

public import GIReduce.LogSquared.Coordinates.NativeAt

@[expose] public section

/-!
# The two remaining inputs to each refined mixed comparison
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

variable [Fintype (Whole C c main (orbits C))] {n : ℕ}
    (hs : listGroup (generatorsAt C c main a n) = cut C c main a)

structure Realization {G X ι H F W : Type} [Group G] [Group H] [Field F]
    [AddCommGroup W] [Module F W] [Fintype X] [DecidableEq X] [DecidableEq ι]
    (A : Mixed.Layout G X ι) (f : H →* A.ambient) (ρ : LinearRight F H W) where
  model : LineModel A F W
  factor : ∀ g : H, ∃ α : Fˣ, ∀ y, model.model.act (f g) y = (α : F) • ρ.act g y
  size : ℕ
  basis : Basis (Fin size) F W

abbrev Extension :=
  Realization (tableAt C c main a hs) (mapAt C c main a hs)
    (((joined C c main).fixed a).comap (branchGroup C c main a).subtype)

variable (T : Extension C c main a hs) (D : atlasAt C c main a hs) {b : ℕ}

abbrev question (v z : (joined C c main).W a) :=
  (original C c main a).request c main (orbits C) _ hs D T.model T.basis v z

abbrev Replies (cost : ℕ) :=
  ∀ v z, Dispatch.Result (question C c main a hs T D v z).solutions 0 cost

set_option maxHeartbeats 650000 in
def branch (ans : Replies C c main a hs T D b) (v z : (joined C c main).W a) :
    Dispatch.Result (Genuine.restricted ((joined C c main).fixed a)
      (branchGroup C c main a) v z) 0 (b+T.size+(N.scalarDegree+1)^30) :=
  let _ := C.fieldEquality
  (original C c main a).exactBranch c main (orbits C) _ hs D T.model
    ((joined C c main).fixed a) T.factor T.basis C.scalarBasis v z (ans v z)

end Native
end

end GI.LogSquared.Coordinates

