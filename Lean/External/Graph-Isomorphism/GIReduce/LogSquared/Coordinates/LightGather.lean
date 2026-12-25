module

public import GIReduce.LogSquared.Coordinates.LightSearch

@[expose] public section

/-!
# Gathering all nonmodular branches with scalar correction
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

namespace Nonmodular
open PreSource
variable [Fintype (Whole C c main (orbits C))]
    {δ k : ℕ} (e : C.activeSlots → ℕ)
    (hd : ∏ i, e i ≤ δ) (hi : ∀ i, Simple.minIndex (C.movingType i) ≤ (e i ^ 2)^k)

variable (t q : ℕ) (ht : 0 < t) (hp : ¬ p ∣ Nat.card N.action.left.range)
    (B : Compare C c main e hd hi t q)

set_option maxHeartbeats 900000 in
def one (v z : (joined C c main).W a) :
    Dispatch.Result (Genuine.restricted ((joined C c main).fixed a)
      (branchGroup C c main a) v z) 0
      (ticketAt C c main a t (ScalarRates.overhead q) δ k) :=
  let hs := available C e hd hi
  let T := PreSource.supplied C c main hs a
  let D := PreSource.chartsAt C c main hs a
  let ans := B a (light_types C c main hs hp a)
  (branch C c main a (generated C c main e hd hi a) T D ans v z).relax
    (ScalarRates.price q (Nat.pow_pos (by decide : 0 < 2))
      (dimension_bound C c main a T.basis) ((field_bound C).trans
        (show N.dimension ≤ radius N.dimension δ k from Nat.le_add_right _ _)))

def rowCost (m l δ k t q : ℕ) :=
  totalAt m δ k t * (m + radius l δ k + 2)^ScalarRates.overhead q

set_option maxHeartbeats 900000 in
def solve (v z : (joined C c main).W a) :
    Dispatch.Result (Genuine.solutions ((joined C c main).fixed a) v z)
      0 (rowCost N.action.weight N.dimension δ k t q) :=
  let out := (PreSource.searched C c main a (available C e hd hi)).1
  let localSolver := one C c main a e hd hi t q hp B v
  (Genuine.gather _ _ v z _ out.covers localSolver).relax (by
    rw [ticketAt,← mul_assoc]
    exact Nat.mul_le_mul_right _ (all_cosets C c main a e hd hi t ht))

end Nonmodular
end Native
end

end GI.LogSquared.Coordinates

