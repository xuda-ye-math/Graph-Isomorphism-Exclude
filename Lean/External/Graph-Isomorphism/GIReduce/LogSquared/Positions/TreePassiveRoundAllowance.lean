module

public import GIReduce.LogSquared.Positions.TreePassiveRoundExecuted

@[expose] public section

/-!
# Uniform logarithmic allowances across a bounded number of product changes
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive

/-- The width cap, radius cap and multiplier refer to the current frame.
The index allowance stays fixed. The area allowance halves on each change. -/
def AllowsChanges : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, _, _, _, _ => True
  | k+1, a, b, r, E, q =>
      indexRate a (dropRate 512)*b + 4*(widthRate*b) ≤ E ∧
      areaRate 1 * r^2 * b ≤ q/2 ∧
      AllowsChanges k (radiusRate*a) (widthRate*b) (radiusRate*r) E (q/2)

def weightRate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => indexRate a (dropRate 512) + 4*widthRate +
      weightRate k (radiusRate*a)*widthRate

def areaAllowance : ℕ → ℕ
  | 0 => 0
  | k+1 => 2*(areaRate 1 + areaAllowance k * radiusRate^2 * widthRate)

private theorem weight_step {x y w b E : ℕ} (h : (x + 4*w + y*w)*b ≤ E) :
    x*b + 4*(w*b) ≤ E ∧ y*(w*b) ≤ E := by
  rw [add_mul,add_mul, mul_assoc, mul_assoc] at h
  exact ⟨(Nat.le_add_right _ _).trans h,(Nat.le_add_left _ _).trans h⟩

private theorem area_step {x y u w b r q : ℕ}
    (h : 2*(x + y*u^2*w)*r^2*b ≤ q) :
    x*r^2*b ≤ q/2 ∧ y*(u*r)^2*(w*b) ≤ q/2 := by
  have he : x*r^2*b + y*(u*r)^2*(w*b) ≤ q/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact le_trans (le_of_eq (by ring)) h
  exact ⟨(Nat.le_add_right _ _).trans he,(Nat.le_add_left _ _).trans he⟩

theorem allows_changes {k a b r E q : ℕ} (hw : weightRate k a*b ≤ E)
    (ha : areaAllowance k*r^2*b ≤ q) : AllowsChanges k a b r E q := by
  induction k generalizing a b r q with
  | zero => exact True.intro
  | succ k ih =>
    rw [weightRate] at hw
    rw [areaAllowance] at ha
    exact ⟨(weight_step hw).1,(area_step ha).1,ih (weight_step hw).2 (area_step ha).2⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

