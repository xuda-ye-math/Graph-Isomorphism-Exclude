module

public import GIReduce.LogSquared.Coordinates.RowResult
public import GIReduce.LogSquared.Coordinates.NativeTableInput
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Scalars

@[expose] public section

/-!
# Concrete subgroup generators and vector and scalar dimensions at a refined label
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

abbrev tableAt := (original C c main a).tableAt c main (orbits C)
  (generatorsAt C c main a n) hs

abbrev atlasAt := (original C c main a).atlas c main (orbits C)
  (generatorsAt C c main a n) hs

abbrev mapAt := (original C c main a).φ c main (orbits C)
  (generatorsAt C c main a n) hs

theorem has_atlas : Nonempty (atlasAt C c main a hs) :=
  (original C c main a).available _ _ _ _ _

omit [Fintype (Whole C c main (orbits C))] in
theorem dimension_bound {k : ℕ} (e : Basis (Fin k) N.powerBase.K ((joined C c main).W a)) :
    k ≤ N.action.weight ^ (132+widthPower+4) := by
  have h := (bounds C c main).2.1
  have ha := Finset.single_le_sum (f := fun j =>
      finrank N.powerBase.K ((joined C c main).W j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  rw [finrank_eq_card_basis e,Fintype.card_fin] at ha
  exact ha.trans h

omit [DecidableEq P] [Fintype (Whole C c main (orbits C))] in
include C in
theorem field_bound : N.scalarDegree ≤ N.dimension := by
  have hp : 0 < finrank N.powerBase.K N.V := finrank_pos
  exact (Nat.le_mul_of_pos_right _ hp).trans C.scalarDegree_mul.le

end Native
end

end GI.LogSquared.Coordinates

