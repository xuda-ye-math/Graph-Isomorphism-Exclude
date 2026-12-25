module

public import GIReduce.LogSquared.Coordinates.Coprime
public import GIReduce.LogSquared.Coordinates.PreSourceLeaf

@[expose] public section

/-!
# Nonmodular leaves require only replies on light types

The bound for one original slot is a caller input. The product is taken
before passing to the fourth power. The field of the covering group does
not enter the coprimality hypothesis.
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

omit [Nontrivial N.V] [DecidableEq P] in
theorem slotProduct_le {δ k : ℕ} (e : C.activeSlots → ℕ)
    (hd : ∏ i, e i ≤ δ) (hi : ∀ i, Simple.minIndex (C.movingType i) ≤ (e i ^ 2)^k) :
    slotProduct C ≤ δ^(2*k) := by
  rw [pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hd 2) k)
  rw [← Finset.prod_pow,← Finset.prod_pow]
  exact Finset.prod_le_prod fun i _ => hi i

namespace PreSource

variable [Fintype (Whole C c main (orbits C))]
    {n : ℕ} (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)
    (hd : N.dimension ≤ n) (t q : ℕ) (ht : 0 < t)

def LightTypes (j : (joined C c main).I) : Prop :=
  ∀ i, (original C c main j).costs c main (orbits C) _ (ready C c main hs j) i <
    Cutoff.threshold N.action.weight

variable (hp : ¬ p ∣ Nat.card N.action.left.range)

include hp in
theorem light_types (j : (joined C c main).I) : LightTypes C c main hs j := by
  rintro (i|i)
  · exact Row.all_light C c main (orbits C) hp (original C c main j)
      (.inl (((original C c main j).scanBlocks c main (orbits C) _ (ready C c main hs j)).embed i))
  · exact Row.one_light _

abbrev LightReplies :=
  ∀ j, LightTypes C c main hs j →
    Replies C c main j (ready C c main hs j) (supplied C c main hs j)
      (chartsAt C c main hs j) (ticket C c main j (n := n) t q)

variable (B : LightReplies C c main hs t q)

def from_light : Requests C c main hs t q :=
  fun j => B j (light_types C c main hs hp j)

include hd ht hp B in
theorem coprime_leaf (x : N.VectorPair) :
    let A := joined C c main
    let L := entries C c main hs hd t q ht (from_light C c main hs t q hp B)
    MatchTable.entryWork A x L ≤ correctedBudget d N.action.weight n t q ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish C.simple x z) :=
  leaf C c main hs hd t q ht (from_light C c main hs t q hp B) x

end PreSource
end Native
end

end GI.LogSquared.Coordinates
