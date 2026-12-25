module

public import GIReduce.LogSquared.Coordinates.LightGather

@[expose] public section

/-!
# A polynomial bound independent of the degree parameter at nonmodular leaves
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

def power (k t q : ℕ) :=
  (132+widthPower)*2 + ((716*t + (2*k)*LocalBudget.exponent*t) +
    (2*k+1)*ScalarRates.overhead q)

private theorem absorb (m l δ r : ℕ) :
    m + (l + δ^r) + 2 ≤ (m+l+δ+3)^(r+1) := by
  let y := m+l+δ+3
  have hy : 0 < y := by unfold y; omega
  have hp : 0 < y^r := Nat.pow_pos hy
  have h : δ^r ≤ y^r := Nat.pow_le_pow_left (by unfold y; omega) _
  have hs : m+l+2 ≤ (m+l+2)*y^r := Nat.le_mul_of_pos_right _ hp
  change _ ≤ y^(r+1)
  rw [pow_succ',show y = m+l+δ+3 from rfl]
  have hx := Nat.mul_le_mul_right ((m+l+δ+3)^r) (show m+l+2+1 ≤ m+l+δ+3 by omega)
  rw [add_mul,one_mul] at hx
  unfold y at *
  omega

theorem polynomial (m l δ k t q : ℕ) :
    m^((132+widthPower)*2) * rowCost m l δ k t q ≤ (m+l+δ+3)^power k t q := by
  unfold power rowCost totalAt radius
  rw [pow_add,pow_add (m+l+δ+3) (716*t + (2*k)*LocalBudget.exponent*t),
    pow_add (m+l+δ+3) (716*t),pow_mul (m+l+δ+3) (2*k+1)]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (absorb _ _ _ _) _))

end Nonmodular
end Native
end

end GI.LogSquared.Coordinates

