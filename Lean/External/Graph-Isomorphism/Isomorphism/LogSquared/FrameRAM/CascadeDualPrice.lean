module

public import Isomorphism.LogSquared.FrameRAM.CascadeTotal
public import Isomorphism.LogSquared.FrameRAM.CascadeShell
public import GIReduce.LogSquared.Positions.TreeDualTraceGap

@[expose] public section

/-! # Geometric pricing of one panel before its change of coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open DualAxis FrameTree FrameTree.Levels
namespace Dual
/-- The fixed passive weight is held throughout the current panel. The
factor for the remaining changes is spent only at the strict exits. -/
structure Rate where
  r : ℕ
  W : ℕ
  k : ℕ
  u : ℕ
  passive : ℕ

namespace Rate
variable (x : Rate) (v : Node)

abbrev meter := panelMeter x.passive x.r x.W threshold x.k x.u
def factor := (1 + x.meter.gap) * 2^x.passive
def price := x.factor * v.v.budget 0
def envelope := frameFactor x.r x.W threshold (x.k+1) x.u * v.v.weight x.passive
def balance := frameFactor x.r x.W threshold x.k (x.u/2) *
  2^(shiftBits x.r x.W) * v.v.weight x.passive

theorem weight : 2^x.passive * Filters.price v 0 = v.v.weight x.passive := by
  unfold Filters.price Instance.weight mass
  rw [zero_add,pow_add,mul_left_comm]

theorem strict (pos : 0 < v.v.d) :
    1 + x.balance v ≤ x.factor * Filters.price v 0 := by
  rw [factor,mul_assoc,x.weight,add_mul,one_mul]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (panelFactor x.passive))
  rw [← x.weight]
  exact (pricePositive pos).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

theorem bound (cut : v.z.M + 1 ≤ scanReserve x.r x.W threshold)
    (tuned : v.v.Tuned) (ha : v.v.area ≤ DualAxis.scale (32*x.r) threshold*x.u) :
    x.price v ≤ x.envelope v := by
  have hf : 1+x.meter.gap ≤ x.meter.factor v.z := by
    change 1 + _ ≤ 1 + 2^v.z.M * 1 + _
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  have le := hf.trans (full_factor (a := x.passive) (k := x.k)
    (E := shiftBits x.r x.W) (q := DualAxis.scale (32*x.r) threshold*x.u)
    (z := v.z) cut)
  unfold price factor
  rw [Nat.mul_right_comm (1+_)]
  have h := v.v.scale tuned 0
  have w := Nat.mul_le_mul le h
  refine (Nat.mul_le_mul_right (2^x.passive) w).trans ?_
  rw [mul_assoc, mul_assoc, mul_comm _ (2^x.passive)]
  unfold envelope frameFactor
  have hw : 2^x.passive * v.v.weight 0 = v.v.weight x.passive := x.weight v
  rw [hw,← mul_assoc,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have s := spend Test.familyCap (shiftBits x.r x.W) x.k ha
  omega
end Rate
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
