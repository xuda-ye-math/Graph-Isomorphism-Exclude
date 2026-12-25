module

public import GIReduce.LogSquared.Positions.TreePrice
public import GIReduce.LogSquared.Positions.TreeScan

@[expose] public section

/-!
# The initial active mass from the actual lists of the heavy charts
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

def activeBits (i : Heavy A w u) :=
  1 + Nat.clog 2 (D.chart (A.color i.val)).elements.rows.length

def initialMass := ∑ i, activeBits D i

omit [DecidableEq X] in
theorem initial_order : Nat.card (HeavyProduct D) ≤ 2^initialMass D := by
  rw [HeavyProduct,Nat.card_pi,initialMass,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro i _
  let E := (D.chart (A.color i.val)).elements
  let _ := Fintype.ofList E.rows E.all
  rw [activeBits,(D.chart (A.color i.val)).elements.length]
  exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

theorem width_pos (i : Heavy A w u) : 1 ≤ (productNamed D).width i := by
  rw [product_width]
  exact (Nat.clog_pos (by decide : 1 < 2) (show 1 < u+2 by omega)).trans_le i.property

include h in
theorem active_bound (i : Heavy A w u) :
    activeBits D i ≤ (r+1)*(productNamed D).width i := by
  have hs : activeBits D i ≤ 1 + (productNamed D).width i ^ 2 := by
    rw [activeBits,product_width]
    exact Nat.add_le_add_left (Nat.clog_le_of_le_pow (D.chart _).sizes.1) _
  rw [Nat.succ_mul,Nat.add_comm]
  refine hs.trans (Nat.add_le_add (width_pos D i) ?_)
  rw [sq]
  exact Nat.mul_le_mul_right _ ((product_limits D h).2.2 i)

include h in
theorem initial_mass_bound : initialMass D ≤ (r+1)*LinearLayout.mass A w := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => active_bound D h i)).trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (product_mass D)

include h in
theorem maximum_bound (i : Heavy A w u) : activeBits D i ≤ (r+1)*r :=
  (active_bound D h i).trans (Nat.mul_le_mul_left _ ((product_limits D h).2.2 i))

end Chart

end Mixed
end GI.LogSquared.Positions
end

