module

public import Isomorphism.LogSquared.FrameRAM.FrameBudget
public import GIReduce.LogSquared.Positions.TreePassiveRoundFirstScan
public import GIReduce.LogSquared.Positions.TreePassiveRoundSwitchCost

@[expose] public section

/-! # The frame allowance has a linear width term and a quadratic radius term -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.LogSquared.Positions

variable {p ℓ C r : ℕ} [Fact p.Prime]

def letterRate := (40 + 8*Test.familyCap)*257

theorem scan_cost {z : Limits} (H : Window z ℓ) :
    scanBits z ≤ 2*(z.M + 4*z.t*z.a) + letterRate*z.r^2 := by
  have ht : z.t ≤ 256*z.r :=
    (Nat.le_self_pow (by decide : 8 ≠ 0) z.t).trans H.below
  have ht' : z.t+1 ≤ 257*z.r := by have := H.positive; omega
  apply Nat.add_le_add_left
  refine (Nat.le_add_right _ 4).trans ((FrameTree.price z.t Test.familyCap z.r H.positive).trans ?_)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht')).trans ?_
  unfold letterRate
  exact le_of_eq (by ring)

theorem first_cost {Y V : Type} {m : ℕ} (A : InitialFamily p r C)
    (x : Cyclic (ZMod p) (Full A.T Y) m V) :
    scanBits A.limits ≤ (2*firstScanRate C + letterRate)*(A.widthSum + r^2) := by
  have w : Window A.limits ((Passive.eighth r)^14) := start_window A.positive _ _
  apply (scan_cost w).trans
  rw [add_mul, mul_assoc 2 (firstScanRate C)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (A.first_scan_bound x))
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

def changedRate := 2*scanRate 1 + letterRate*radiusRate^2

theorem change_cost {z : Limits} {Y : Type} {a : ℕ} {v : Instance p Y z}
    (D : Change v a ℓ) (j : D.step.Job) (hp : 0 < (D.step.next j).child.d) :
    scanBits (D.step.next j).limits ≤ changedRate * (v.P.widthSum+z.r^2) := by
  apply (scan_cost ((D.step.next j).code hp).window).trans
  rw [(D.step.next j).threshold, changedRate, add_mul, mul_assoc 2 (scanRate 1), mul_assoc letterRate]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (D.scan j)) (Nat.mul_le_mul_left _ ?_)
  apply (Nat.pow_le_pow_left (D.radius j) 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

end Node

end GI.LogSquared.FrameRAM
end
