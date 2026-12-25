module

public import GIReduce.LogSquared.Coordinates.NativeBranch
public import GIReduce.LogSquared.Coordinates.ScalarRates

@[expose] public section

/-!
# Charging scalar correction at every refined label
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

variable (T : Extension C c main a hs) (D : atlasAt C c main a hs)
    (t q : ℕ) (hd : N.dimension ≤ n)

def ticket := allowance C c main a t * (N.action.weight+n+2)^q

def corrected (ans : Replies C c main a hs T D (ticket C c main a (n := n) t q))
    (v z : (joined C c main).W a) :
    Dispatch.Result (Genuine.restricted ((joined C c main).fixed a)
      (branchGroup C c main a) v z) 0
      (ticket C c main a (n := n) t (ScalarRates.overhead q)) :=
  (branch C c main a hs T D ans v z).relax
    (ScalarRates.price q (Nat.pow_pos (by decide : 0 < 2))
      (dimension_bound C c main a T.basis) ((field_bound C).trans hd))

variable {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)
    (hn : Nat.card X ≤ n) (ht : 0 < t)

def tableWork (d m n t q : ℕ) :=
  bulk d m n t * (m+n+2)^(ScalarRates.overhead q)

include S hπ hn ht in
theorem combined_price :
    (representativesAt C c main a n).length *
      ticket C c main a (n := n) t (ScalarRates.overhead q) ≤ tableWork d N.action.weight n t q := by
  rw [ticket,← mul_assoc]
  exact Nat.mul_le_mul_right _ (branch_expense C c main a S π hπ hn ht)

def complete (ans : Replies C c main a hs T D (ticket C c main a (n := n) t q))
    (v z : (joined C c main).W a) :
    Dispatch.Result (Genuine.solutions ((joined C c main).fixed a) v z)
      0 (tableWork d N.action.weight n t q) :=
  let out := (searched C c main a S π hπ hn).1
  (Genuine.gather _ _ v z _ out.covers (corrected C c main a hs T D t q hd ans v)).relax
    (combined_price C c main a t q S π hπ hn ht)

end Native
end

end GI.LogSquared.Coordinates

