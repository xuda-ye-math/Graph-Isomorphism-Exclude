module

public import GIReduce.LogSquared.Positions.TreeDualChartSites

@[expose] public section

/-!
# Accumulate the actual stack charges over all reached branches
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.Service GI.Position.WreathAction
open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

open Passive Passive.DualAxis
variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)
open GI.FiniteAlgebra.Transport GI.LogSquared.Models
open scoped Stack
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
variable [Fintype ι] [Fact p.Prime]
    {F V : Type} [Field F] [Finite F] [Algebra (ZMod p) F]
    [AddCommGroup V] [Module F V] (M : LineModel A F V)
    {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

variable (main : CFSG) (c : CoverFacts) (f : PolarFacts)

variable [DecidableEq G] (s : List A.ambient) (x y : V)

local notation "solver₀" => heavyService D h M b main c f x
local notation "unit₀" => rowAllowance r (LinearLayout.mass A w) n (finrank (ZMod p) F)

def allStackCost : ℕ :=
  let pairs := (Finset.univ : Finset (Short A w u r × Short A w u r)).toList
  ((liveNames D h s).map fun t =>
    (pairs.map fun q => stackSiteCost D h M b main c f s x y t q.1 q.2).sum).sum

theorem allStackCost_bound :
    allStackCost D h M b main c f s x y ≤
      2^(LinearLayout.mass A w + (8+extra)*(r^2+(u+2))) * unit₀ := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (productCalls_le D M h s x y solver₀))
  unfold allStackCost productCalls
  dsimp only
  rw [← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro t _
  rw [← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro q _
  exact stackSiteCost_bound D h M b main c f s x y t q.1 q.2

private theorem merge_rates (a b m r u P : ℕ) :
    2^(m + a*(r^2+(u+2))) * (2^(b*(m+r^2+1)) * P) ≤
      2^((1+a+b)*(m+r^2+(u+2))) * P := by
  rw [← mul_assoc,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  rw [add_mul (1+a),add_mul 1,one_mul]
  exact Nat.add_le_add (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega)))
    (Nat.mul_le_mul_left _ (by omega))

def stackRate (a b : ℕ) := 1 + (8+a) + b

theorem allStackCost_price :
    allStackCost D h M b main c f s x y ≤
      2^(stackRate extra (comparisonRate threshold highThreshold) *
        (LinearLayout.mass A w+r^2+(u+2))) * (finrank (ZMod p) F * n^2 + 2)^184 := by
  refine (allStackCost_bound D h M b main c f s x y).trans ?_
  rw [rowAllowance,stackRate]
  exact merge_rates _ _ _ _ _ _

end Chart

end Mixed
end GI.LogSquared.Positions
end

