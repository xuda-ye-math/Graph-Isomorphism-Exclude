module

public import GIReduce.LogSquared.Positions.TreePassiveRoundOrder

@[expose] public section

/-!
# The aggregate order charge for alternating and nonalternating discarded coordinates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (omitSet : Finset (Index P))
open Subgroup

variable {I : Type} [Fintype I] (A : Named G I) (t : ℕ)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

omit [Fintype (minima Q)] in
theorem loss_eq :
    loss P omitSet = ∑ i ∈ omitSet, Nat.clog 2 (Nat.card (simpleType P i)) :=
  (Finset.sum_subtype _ (p := fun i => i ∈ omitSet) (fun _ => Iff.rfl)
    (fun i => Nat.clog 2 (Nat.card (simpleType P i)))).symm

include hq main h hw in
theorem alternating_loss [Finite Q] [Group.IsSolvable q.ker] (hr : RadicalFree Q)
    (m : omitSet → ℕ) (hm : ∀ i, 5 ≤ m i)
    (e : ∀ i : omitSet, alternatingGroup (Fin (m i)) ≃* simpleType P i.val) :
    t * loss P omitSet ≤ 54 * Named.countRate * (Nat.clog 2 (r+2))^2 * ∑ i, A.width i := by
  have hu := counted_letters q hq P omitSet A t main h hw m e
  have hv : loss P omitSet ≤ 54 * Nat.clog 2 (r+2) * (∑ i, m i / 5) := by
    rw [loss, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Nat.card_congr (e i).toEquiv]
    refine letter_price (hm i) ?_
    rw [Nat.card_congr (e i).toEquiv]
    exact simple_order q hq P A t h hw hr i.val
  have hl : Nat.clog 2 r ≤ Nat.clog 2 (r+2) := Nat.clog_mono_right 2 (by omega)
  refine (Nat.mul_le_mul_left t hv).trans ?_
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ hl)))).trans_eq (by ring)

def priced (c r : ℕ) := ∀ i ∈ omitSet, Nat.clog 2 (Nat.card (simpleType P i)) ≤
  c * ((Nat.clog 2 (r+2))^2 + Movement.axisBits (simpleType P) i)

include hq main h hw in
theorem priced_loss {c : ℕ} (hp : priced P omitSet c r) :
    t * loss P omitSet ≤ c * (Named.countRate * (Nat.clog 2 (r+2))^3 +
      LayerCharge.rate * t) * ∑ i, A.width i := by
  classical
  obtain ⟨hn,_,hb,_⟩ := socle_bounds A t q hq P main h hw
  let l := Nat.clog 2 (r+2)
  let w := ∑ i, A.width i
  have hc : t * omitSet.card ≤ Named.countRate * (l * w) := by
    refine (Nat.mul_le_mul (show t ≤ 4*t+1 by omega) (Finset.card_le_univ _)).trans
      (hn.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)))
    · exact Nat.clog_mono_right _ (by omega)
    · exact Finset.sum_le_sum fun i _ => Upper.dim_le A i
  have hs : loss P omitSet ≤ c * (omitSet.card * l^2 + LayerCharge.rate*w) := by
    rw [loss_eq]
    refine (Finset.sum_le_sum hp).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
      ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hb) _)
  refine (Nat.mul_le_mul_left t hs).trans ?_
  calc
    _ = c * ((t * omitSet.card) * l^2 + LayerCharge.rate * t * w) := by ring
    _ ≤ c * ((Named.countRate * (l*w)) * l^2 + LayerCharge.rate * t * w) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _)
    _ = _ := by dsimp [w,l]; ring

end Passive

end Mixed
end GI.LogSquared.Positions
end

