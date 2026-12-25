module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualDriver

@[expose] public section

/-! # Every change spends the square of its total prime dimension -/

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
namespace Rate
variable (x : Rate) (v : Node) {w : ℕ}

/-- Charge at the receiving end, including levels not yet visited. -/
def allowance (w m : ℕ) :=
  frameFactor x.r x.W threshold x.k (x.u / 2) * (m^2 * 2^(66*w))

theorem transfer {Y : Type} (l : List Y) (d c : Y → ℕ)
    (hr : 0 < x.r) (hw : w ≤ x.W)
    (old : v.v.d^2 * 2^(66*w) ≤ v.v.weight x.passive)
    (total : (l.map d).sum ≤ levelLimit x.r w * v.v.d)
    (price : ∀ i ∈ l, c i ≤ x.allowance w (d i)) :
    (l.map c).sum ≤ x.balance v := by
  refine (List.sum_le_sum price).trans ?_
  unfold allowance balance
  rw [List.sum_map_mul_left,List.sum_map_mul_right,mul_assoc]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul_right _ ((sum_squares l d).trans
    (Nat.pow_le_pow_left total 2))).trans ?_
  rw [mul_pow,mul_assoc]
  refine Nat.mul_le_mul ?_ old
  unfold levelLimit
  rw [← pow_mul,Nat.mul_comm _ 2]
  exact Nat.pow_le_pow_right (by decide) (transfer_bits hr hw)

theorem next {y : Rate} (a : Node) (eq : y.r = x.r) (eq' : y.W = x.W)
    (hk : y.k+1 = x.k) (hu : y.u = x.u / 2)
    (cut : a.z.M + 1 ≤ scanReserve y.r y.W threshold)
    (tuned : a.v.Tuned) (ha : a.v.area ≤ DualAxis.scale (32*y.r) threshold*y.u)
    (cost : a.v.weight y.passive ≤ a.v.d^2 * 2^(66*w)) :
    y.price a ≤ x.allowance w a.v.d := by
  refine (y.bound a cut tuned ha).trans ?_
  unfold envelope allowance
  rw [eq,eq',hk,hu]
  exact Nat.mul_le_mul_left _ cost

end Rate
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
