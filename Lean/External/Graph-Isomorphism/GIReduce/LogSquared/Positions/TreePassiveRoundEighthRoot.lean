module

public import GIReduce.LogSquared.Positions.TreePassiveRoundAggregate

@[expose] public section

/-!
# An integer eighth root for all eight changes
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive

theorem eighth_exists (r : ℕ) : ∃ t : ℕ, r ≤ t^8 :=
  ⟨r,Nat.le_self_pow (by decide) _⟩

def eighth (r : ℕ) := Nat.find (eighth_exists r)

theorem eighth_spec (r : ℕ) : r ≤ (eighth r)^8 := Nat.find_spec (eighth_exists r)

theorem eighth_bounds {r : ℕ} (hr : 0 < r) : 0 < eighth r ∧ eighth r ^ 8 ≤ 256*r := by
  have lo := eighth_spec r
  have ht : 0 < eighth r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at lo
    simp at lo
    omega
  refine ⟨ht,?_⟩
  by_cases he : eighth r = 1
  · rw [he,one_pow]; omega
  have hm : (eighth r - 1)^8 < r :=
    lt_of_not_ge (Nat.find_min (eighth_exists r) (show eighth r - 1 < eighth r by omega))
  have h := Nat.pow_le_pow_left (show eighth r ≤ 2*(eighth r-1) by omega) 8
  rw [mul_pow] at h
  exact h.trans (Nat.mul_le_mul_left _ hm.le)

theorem eighth_products {r t b : ℕ} (ht : 0 < t) (hu : t^8 ≤ 256*r)
    (hb : b ≤ t^14) :
    b ≤ (t^7)^2 ∧ t^7*(t+1) ≤ 512*r ∧ t*b ≤ 65536*r^2 ∧ b ≤ 65536*r^2 := by
  have ht' : t*b ≤ 65536*r^2 := by
    refine (Nat.mul_le_mul_left _ hb).trans ?_
    calc
      t*t^14 = t^15 := by ring
      _ ≤ t^16 := Nat.pow_le_pow_right ht (by decide)
      _ = (t^8)^2 := by rw [← pow_mul]
      _ ≤ (256*r)^2 := Nat.pow_le_pow_left hu 2
      _ = _ := by ring
  refine ⟨by rwa [← pow_mul],?_,ht',(Nat.le_mul_of_pos_left _ ht).trans ht'⟩
  refine (Nat.mul_le_mul_left _ (show t+1 ≤ 2*t by omega)).trans ?_
  rw [mul_left_comm,← pow_succ]
  change 2*t^8 ≤ 512*r
  omega

end Passive

end Mixed
end GI.LogSquared.Positions
end

