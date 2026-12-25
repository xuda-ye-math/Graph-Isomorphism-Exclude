module

public import GIReduce.LogSquared.Positions.TreePassiveIndex

@[expose] public section

/-!
# The full socle index fits the product-change budget using the elementary outer bound
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {Q : Type} [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]

variable [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

/-- Charging the outer contribution to the sum of the minimum-degree
logarithms permits a linear term in the inherited width. -/
theorem index_arithmetic {k r a b n w : ℕ}
    (hk : (4*t+1)*k ≤ Named.countRate * (Nat.clog 2 r * n))
    (hn : n ≤ w) (hb : b ≤ LayerCharge.rate * w)
    (ha : a ≤ 2*Nat.clog 2 r*k + CFSG.Scale.outerPower*b) :
    t*a ≤ (2*Named.countRate*(Nat.clog 2 r)^2 +
      CFSG.Scale.outerPower*LayerCharge.rate*t)*w := by
  refine (Nat.mul_le_mul_left t ha).trans ?_
  rw [mul_add,add_mul]
  apply Nat.add_le_add
  · calc
      _ = 2*Nat.clog 2 r*(t*k) := by ring
      _ ≤ 2*Nat.clog 2 r*(Named.countRate*(Nat.clog 2 r*w)) :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right k (show t ≤ 4*t+1 by omega)).trans
          (hk.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn))))
      _ = _ := by ring
  · exact (Nat.mul_le_mul_left t (Nat.mul_le_mul_left _ hb)).trans_eq (by ring)

include hq main h hw in
theorem index_cost [Finite Q] [Group.IsSolvable q.ker] (hr : RadicalFree Q) :
    t*Nat.clog 2 (layer q P).index ≤ (2*Named.countRate*(Nat.clog 2 r)^2 +
      CFSG.Scale.outerPower*LayerCharge.rate*t)*(∑ i, A.width i) := by
  have hb := socle_bounds A t q hq P main h hw
  have hc := socle_index q hq P hr (power_degree A t q hq P h hw hr) main
  exact index_arithmetic t hb.1 (Finset.sum_le_sum fun i _ => Upper.dim_le A i)
    hb.2.2.1 (Nat.clog_le_of_le_pow hc)

end Passive

end Mixed
end GI.LogSquared.Positions
end

