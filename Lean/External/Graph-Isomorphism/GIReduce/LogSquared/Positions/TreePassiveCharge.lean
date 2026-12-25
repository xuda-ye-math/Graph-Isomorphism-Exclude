module

public import GIReduce.LogSquared.Positions.TreePassiveOnto

@[expose] public section

/-!
# Charge the new factors on the subgroup fixing both old and new passive data
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)
open GI.Vector.Source Function
variable (H : Subgroup G) {Q J : Type} [Group Q] [Fintype J] {T : J → Type}
    [∀ i, Group (T i)] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
    [∀ i, Group.IsPerfect (T i)] (p : H →* ∀ i, T i) (q : H →* Q)
    (hp : Surjective p) {b : ℕ} (hs : Small b Q) (ht : ∀ i, 2^b < Nat.card (T i))
    (hn : q.ker ≤ N.subgroupOf H) (h : Gap A N t)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
include hp hs ht hn h main

theorem weighted :
    (4*t+1) * ∑ i, Nat.clog 2 (Nat.card (T i)) ≤ Named.orderRate * A.squareCost := by
  let B := (A.onGroup H.subtype).onGroup q.ker.subtype
  have hg : Gap B ⊤ t := by
    intro U hu _ hv
    apply restrict _ _ t (restrict _ _ t h H) q.ker U hu _ hv
    exact fun v _ => hn v.property
  let _ : ∀ i, Finite (B.E i) := fun i => inferInstanceAs (Finite (A.E i))
  let u := p.comp q.ker.subtype
  exact (B.gap_price u main (on_kernel p q hp hs ht) (projected B t u hg)).2

theorem contraction {C : ℕ} (w : J → ℕ)
    (hw : ∀ i, w i ≤ C * Nat.clog 2 (Nat.card (T i))) :
    (4*t+1) * ∑ i, w i ≤ C * Named.orderRate * A.squareCost := by
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw i)
  rw [← Finset.mul_sum] at hb
  apply (Nat.mul_le_mul_left _ hb).trans
  rw [mul_left_comm,mul_assoc C Named.orderRate]
  exact Nat.mul_le_mul_left C (weighted A N t H p q hp hs ht hn h main)

theorem halves {C : ℕ} (w : J → ℕ)
    (hw : ∀ i, w i ≤ C * Nat.clog 2 (Nat.card (T i)))
    (hc : 2*(C*Named.orderRate) ≤ 4*t+1) : 2 * ∑ i, w i ≤ A.squareCost := by
  have he := contraction A N t H p q hp hs ht hn h main w hw
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (4*t))
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left 2 he).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hc)

end Passive

end Mixed
end GI.LogSquared.Positions
end

