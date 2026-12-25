module

public import GITheory.LogSquared.Positions.UpperOrder
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# Paying for the permutation action from the unweighted movement bound
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Named
open Module
variable {G I : Type} [Group G] [Fintype I] (A : Named G I)

def dimensions := ∑ i, finrank (A.E i) (A.V i)

theorem square_width {r : ℕ} (hw : ∀ i, A.width i ≤ r) :
    A.squareCost ≤ A.dimensions * r := by
  rw [dimensions,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)

theorem linear_width [∀ i, Finite (A.E i)] {r : ℕ} (hw : ∀ i, A.width i ≤ r) :
    A.linearCost ≤ Nat.clog 2 r * A.dimensions := by
  rw [dimensions,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _
    (Nat.clog_mono_right _ ((Upper.dim_le A i).trans (hw i)))

end Named

namespace Upper
open Named

theorem square_log (r : ℕ) : Nat.clog 2 r ^ 2 ≤ 32 * r := by
  by_cases hr : 1 < r
  · have h := Binary.polynomial_le (Nat.clog 2 r) 2
    refine (Nat.pow_le_pow_left (Nat.le_succ _) 2).trans (h.trans ?_)
    change 16 * 2 ^ Nat.clog 2 r ≤ 32 * r
    have := Binary.pow_clog_le hr
    omega
  have h : Nat.clog 2 r ≤ 0 := Nat.clog_le_of_le_pow (by omega)
  rw [Nat.eq_zero_of_le_zero h]
  exact Nat.zero_le _

def fixedRate := 64 * countRate + rate * orderRate

theorem collect {r m b l w n : ℕ} (hr : 0 < r)
    (hc : r*m ≤ countRate*l) (ho : r*b ≤ orderRate*w)
    (hl : l ≤ Nat.clog 2 r*n) (hw : w ≤ n*r) :
    2*Nat.clog 2 r*m + rate*b ≤ fixedRate*n := by
  apply Nat.le_of_mul_le_mul_left _ hr
  rw [mul_add,fixedRate,add_mul,mul_add]
  apply Nat.add_le_add
  · calc
      _ = 2 * Nat.clog 2 r * (r*m) := by ring
      _ ≤ 2 * Nat.clog 2 r * (countRate*(Nat.clog 2 r*n)) :=
        Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ hl))
      _ = 2*countRate*n*(Nat.clog 2 r ^ 2) := by ring
      _ ≤ 2*countRate*n*(32*r) := Nat.mul_le_mul_left _ (square_log r)
      _ = _ := by ring
  rw [mul_left_comm r rate,mul_assoc rate, mul_left_comm r rate,mul_left_comm r orderRate,
    mul_comm r n]
  exact Nat.mul_le_mul_left _ (ho.trans (Nat.mul_le_mul_left _ hw))

end Upper

end GI.LogSquared.Positions
end

