module

public import GIReduce.LogSquared.Coordinates.LightCost

@[expose] public section

/-!
# Light replies and total coset cost from the original slot dimensions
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

def radius (m δ k : ℕ) := m + δ^(2*k)

omit [Nontrivial N.V] [DecidableEq P] in
include hd hi in
theorem available :
    slotProduct C ^ LocalBudget.exponent ≤ radius N.dimension δ k ^ sourcePower :=
  of_slots C ((slotProduct_le C e hd hi).trans (Nat.le_add_left _ _))

def allowanceAt (t : ℕ) :=
  2^(t * lightCharge C c main (orbits C) (original C c main a))

def totalAt (m δ k t : ℕ) :=
  (m+2)^(716*t) * δ^((2*k)*LocalBudget.exponent*t)

include hd hi in
theorem all_cosets (t : ℕ) (ht : 0 < t) :
    (representativesAt C c main a (radius N.dimension δ k)).length *
      allowanceAt C c main a t ≤ totalAt N.action.weight δ k t := by
  rw [(PreSource.searched C c main a (available C e hd hi)).2.1]
  exact light_cost_by_dimension C c main (orbits C) (original C c main a) e hd hi t ht

variable (t q : ℕ)

abbrev generated (j : (joined C c main).I) :=
  PreSource.ready C c main (available C e hd hi) j

def ticketAt (δ k : ℕ) :=
  allowanceAt C c main a t * (N.action.weight + radius N.dimension δ k + 2)^q

/-- The price contains no degree-dependent factor. Only genuinely light
actions may be submitted. -/
abbrev Compare :=
  ∀ j, LightTypes C c main (available C e hd hi) j →
    Replies C c main j (generated C c main e hd hi j)
      (PreSource.supplied C c main (available C e hd hi) j)
      (PreSource.chartsAt C c main (available C e hd hi) j) (ticketAt C c main j t q δ k)

end Nonmodular
end Native
end

end GI.LogSquared.Coordinates

