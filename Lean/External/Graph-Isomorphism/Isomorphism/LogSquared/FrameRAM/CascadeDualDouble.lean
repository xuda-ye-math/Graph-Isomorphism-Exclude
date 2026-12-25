module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualTransfer

@[expose] public section

/-! # A strict change can double its total prime dimension once -/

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

theorem doubleLimit (hr : 0 < x.r) (hw : w ≤ x.W) :
    (2 * levelLimit x.r w)^2 ≤ 2^(shiftBits x.r x.W) := by
  have hs := Nat.sqrt_pos.mpr hr
  have room : (4*changeRate+3072)*w / x.r.sqrt <
      (4*changeRate+3072)*(x.W / x.r.sqrt + 1) := by
    apply (Nat.div_lt_iff_lt_mul hs).mpr
    rw [Nat.mul_assoc, Nat.mul_comm (_ + 1) x.r.sqrt]
    exact Nat.mul_lt_mul_of_pos_left (hw.trans_lt (Nat.lt_mul_div_succ _ hs))
      (Nat.add_pos_right _ (by decide))
  unfold levelLimit shiftBits shiftRate
  rw [← pow_succ' (2 : ℕ), ← pow_mul, Nat.mul_comm _ 2, Nat.mul_assoc 2]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 room)

theorem transfer_double {Y : Type} (l : List Y) (d c : Y → ℕ)
    (hr : 0 < x.r) (hw : w ≤ x.W)
    (old : v.v.d^2 * 2^(66*w) ≤ v.v.weight x.passive)
    (total : (l.map d).sum ≤ 2 * levelLimit x.r w * v.v.d)
    (price : ∀ i ∈ l, c i ≤ x.allowance w (d i)) :
    (l.map c).sum ≤ x.balance v := by
  refine (List.sum_le_sum price).trans ?_
  unfold allowance balance
  rw [List.sum_map_mul_left,List.sum_map_mul_right,mul_assoc]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul_right _ ((sum_squares l d).trans
    (Nat.pow_le_pow_left total 2))).trans ?_
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul (x.doubleLimit hr hw) old

theorem transfer_one {m c : ℕ} (hr : 0 < x.r) (hw : w ≤ x.W)
    (old : v.v.d^2 * 2^(66*w) ≤ v.v.weight x.passive)
    (total : m ≤ 2 * levelLimit x.r w * v.v.d)
    (price : c ≤ x.allowance w m) : c ≤ x.balance v := by
  simpa using x.transfer_double v [()] (fun _ => m) (fun _ => c) hr hw old
    (by simpa using total) (fun _ _ => price)

end Rate
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
