module

public import GITheory.LogSquared.Positions.MixedSums

@[expose] public section

/-!
# Removing the two thresholds without paying a logarithm per moving summand
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Upper
open Named Movement

theorem sufficient : Family.cap * countRate ≤ orderRate := by
  have h (c e a : ℕ) (ha : 1 ≤ a) : c * (2*c*e) ≤ c * (2*c*((2*e)^2*4*a)) := by
    have he := Nat.le_self_pow (by decide : 2 ≠ 0) e
    refine Nat.mul_le_mul_left c (Nat.mul_le_mul_left (2*c) ?_)
    calc
      e ≤ (2*e)^2 := he.trans (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := (Nat.le_mul_of_pos_right _ (by decide : 0 < 4)).trans
        (Nat.le_mul_of_pos_right _ ha)
  exact h Family.cap RankLayer.exponent RankLayer.scale (by unfold RankLayer.scale; omega)

theorem combine {s r m b u v w x y : ℕ} (hr : 1 < r) (hs : 0 < s)
    (hc : s^2*(r*m) ≤ s^2*(countRate*u) + countRate*v)
    (ho : s^2*(r*b) ≤ s^2*(orderRate*w) + Family.cap*s*r*countRate*v)
    (hu : u ≤ Nat.clog 2 r*x) (hv : v ≤ s*y) (hw : w ≤ x*r) :
    2*Nat.clog 2 r*m + rate*b ≤ fixedRate*(x+y) := by
  have hp : 0 < s^2 := pow_pos hs _
  apply collect (b := b) (l := Nat.clog 2 r*(x+y)) (w := (x+y)*r)
    (by omega) _ _ le_rfl le_rfl
  · apply Nat.le_of_mul_le_mul_left _ hp
    apply hc.trans
    have h : s ≤ s^2 * Nat.clog 2 r :=
      (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
        (Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide) hr))
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
      (Nat.mul_le_mul_left _ (hv.trans (Nat.mul_le_mul_right _ h)))).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ hp
  apply ho.trans
  have h : Family.cap*s*r*countRate*v ≤ orderRate*(s*r)*(s*y) := by
    rw [show Family.cap*s*r*countRate = Family.cap*countRate*(s*r) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ sufficient) hv
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)) h).trans_eq (by ring)

end Upper

end GI.LogSquared.Positions
end

