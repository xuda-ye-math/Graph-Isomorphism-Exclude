module

public import GIReduce.LogSquared.Positions.TreePassiveRoundInterpolate

@[expose] public section

/-!
# Aggregate active order and period costs on the actual selected product
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree Subgroup
variable {p k b : ℕ} [Fact p.Prime] {Y Q I : Type} {z : Limits}
    (v : Instance p Y z) [Group Q] (q : v.q.H →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [Fintype I] [DecidableEq I] (ι : I → Index P) (hi : Injective ι)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    (h : ∀ i, (D i).KernelBound k)

variable [Fintype Y] (main : CFSG) (gap : Gap (named v.P.L v.q.incl) ⊤ z.t)
variable (hs : Small b v.q.H)
open FrameTree

local notation "newBudget" => nextLimits z k b (pairMass P ι D)
local notation "fresh" => nextPanel v q hq P ι hi D h main gap hs

omit [DecidableEq I] [∀ i, DecidableEq (simpleType P (ι i))] in
include h hs hq hi main gap in
theorem order_total {L : ℕ} (hl : b ≤ L^2) :
    pairMass P ι D ≤ pairRate k * L * (widthRate * v.P.widthSum) := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (D i).small_bits (h i) (axis_threshold v q hq P hs (ι i)) hl
  rw [← Finset.mul_sum] at he
  exact he.trans (Nat.mul_le_mul_left _ (retained_width v q hq P ι hi D main gap).2)

theorem period_total :
    (∑ i, (fresh).w i) ≤ (k+1) * (widthRate * v.P.widthSum) := by
  change (∑ i, (k+1)*w i) ≤ _
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (retained_width v q hq P ι hi D main gap).2

theorem width_total : (fresh).widthSum ≤ widthRate * v.P.widthSum := by
  refine le_trans (b := ∑ i, w i) ?_ (retained_width v q hq P ι hi D main gap).2
  exact Finset.sum_le_sum fun i _ => (D i).width.le


end Passive

end Mixed
end GI.LogSquared.Positions
end

