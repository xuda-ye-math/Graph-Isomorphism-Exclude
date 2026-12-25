module

public import GIReduce.LogSquared.Coordinates.RowScan
public import GIReduce.LogSquared.Coordinates.CosetImage

@[expose] public section

/-!
# Specializing the coset search to a refined label and the original group generators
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

abbrev original := row C c main a

abbrev firstGenerators : List (original C c main a).group :=
  let _ := Classical.typeDecidableEq (joined C c main).I
  stabRows N.gens (joined C c main).labels a

theorem first_top : listGroup (firstGenerators C c main a) = ⊤ :=
  let _ := Classical.typeDecidableEq (joined C c main).I
  stabRows_generated N.gens (joined C c main).labels a N.generated

theorem first_length :
    (firstGenerators C c main a).length ≤
      N.action.weight ^ (132+widthPower) * (2*N.gens.length) := by
  let _ := Classical.typeDecidableEq (joined C c main).I
  exact (stabRows_length N.gens (joined C c main).labels a).trans
    (Nat.mul_le_mul_right _ (bounds C c main).1)

abbrev cut := (original C c main a).limit c main (orbits C)

theorem invisible_cut :
    (N.action.left.comp (original C c main a).group.subtype).ker ≤ cut C c main a :=
  (original C c main a).limit_kernel c main (orbits C)

variable [Fintype (Whole C c main (orbits C))]

def cap (m n : ℕ) := m ^ 458 * n ^ sourcePower

def representativesAt (n : ℕ) := (original C c main a).reps c main (orbits C)
  (firstGenerators C c main a) (cap N.action.weight n)

def generatorsAt (n : ℕ) := (original C c main a).gens c main (orbits C)
  (firstGenerators C c main a) (cap N.action.weight n)

variable {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)
    {n : ℕ} (hn : Nat.card X ≤ n)

include S hπ hn in
theorem cut_index : (cut C c main a).index ≤ cap N.action.weight n := by
  have h := (original C c main a).combined c main (orbits C) S π hπ
  exact ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))).trans h).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))

include S hπ hn in
theorem searched :
    RightCosets.Output (cut C c main a)
      (representativesAt C c main a n) (generatorsAt C c main a n) ∧
    (representativesAt C c main a n).length = (cut C c main a).index ∧
    (generatorsAt C c main a n).length ≤ cap N.action.weight n *
      (2 * (N.action.weight ^ (132+widthPower) * (2*N.gens.length))) := by
  have hi := cut_index C c main a S π hπ hn
  have hout := RightCosets.output _ ((original C c main a).test c main (orbits C))
    ((original C c main a).test_iff c main (orbits C)) _ _ (first_top C c main a) hi
  have hs := (original C c main a).scan c main (orbits C) _ _ (first_top C c main a) hi
  exact ⟨hout,RightCosets.count _ hout.distinct hout.covers,
    hs.2.2.2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (first_length C c main a)))⟩

end Native
end

end GI.LogSquared.Coordinates

