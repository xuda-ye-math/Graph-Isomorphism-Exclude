module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualDouble
public import Isomorphism.LogSquared.FrameRAM.Trail

@[expose] public section

/-! # Active mass and dimension bounds across a strict change -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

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

theorem active_mono {v a : Node} (j : Trail v a) : a.v.active ≤ v.v.active := by
  unfold Instance.active
  exact Finset.sum_le_sum_of_injOn j.site j.site.injective.injOn (Finset.subset_univ _)
    (fun i _ => (j.weight i).le) (fun _ _ _ => Nat.zero_le _)

theorem room_next (x : Rate) {w n m : ℕ} (h : 0 < x.k) (hr : 0 < x.r) (hw : w ≤ x.W)
    (hm : m ≤ 2 * levelLimit x.r w * n) :
    DualAxis.room x.r x.W (x.k-1) * max n m ≤ DualAxis.room x.r x.W x.k * n := by
  have step := DualAxis.room_step x.r x.W (x.k-1)
  rw [Nat.sub_add_cancel h] at step
  have bound := (Nat.le_self_pow (by decide : 2 ≠ 0) (2 * levelLimit x.r w)).trans
    (x.doubleLimit hr hw)
  rw [step,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (max_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    (hm.trans (Nat.mul_le_mul_right _ bound)))

theorem score_next (x : Rate) (h : 0 < x.k) (hs : x.u ≤ 2^x.k * (2*x.W)) :
    x.u / 2 ≤ 2^(x.k-1) * (2*x.W) := by
  apply Nat.div_le_of_le_mul
  rw [← Nat.mul_assoc,← pow_succ',Nat.sub_add_cancel h]
  exact hs

theorem k_pos (x : Rate) {n : ℕ} (hs : x.u ≤ 2^x.k * (2*x.W))
    (a : n ≤ 65*x.u) (b : 130*x.W < n) : 0 < x.k := by
  by_contra h
  have hk : x.k = 0 := by omega
  rw [hk,pow_zero,one_mul] at hs
  omega

end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
