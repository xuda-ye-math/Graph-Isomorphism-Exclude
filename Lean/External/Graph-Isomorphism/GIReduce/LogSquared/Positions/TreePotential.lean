module

public import GIReduce.LogSquared.Positions.TreeScale

@[expose] public section

/-!
# Absorbing square-root costs across changes of representation
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace FrameTree
namespace Levels

theorem half (q : ℕ) : 4*(q/2).sqrt ≤ 3*(q.sqrt+1) := by
  have hs := Nat.sqrt_le (q/2)
  have he : 2*(q/2) ≤ q := Nat.mul_div_le _ _
  have hi : q < (q.sqrt+1)*(q.sqrt+1) := Nat.lt_succ_sqrt q
  by_contra! hn
  nlinarith [Nat.mul_le_mul hn.le hn.le]

/-- The last parameter bounds the product of active mass and per-level width. -/
def reserve (m E k q : ℕ) :=
  (4 * Plan.factor m + E + 1)*k + 4 * Plan.factor m * q.sqrt

theorem mono {q z : ℕ} (m E k : ℕ) (h : z ≤ q) :
    reserve m E k z ≤ reserve m E k q :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt h)) _

theorem spend {q z : ℕ} (m E k : ℕ) (h : z ≤ q) :
    Plan.factor m * (z.sqrt+1) + (reserve m E k (q/2) + E + 1) ≤
      reserve m E (k+1) q := by
  have hh := Nat.mul_le_mul_left (Plan.factor m) (half q)
  have hz := Nat.mul_le_mul_left (Plan.factor m) (Nat.sqrt_le_sqrt h)
  unfold reserve
  nlinarith

structure Bill where
  mass : ℕ
  weight : ℕ
  work : ℕ

theorem combine (L : List Bill) (a E w : ℕ)
    (h : ∀ z ∈ L, z.work ≤ 2^a * z.weight)
    (hs : (L.map Bill.weight).sum ≤ 2^E*w) :
    w + (L.map Bill.work).sum ≤ 2^(a+E+1)*w := by
  have hh := List.sum_le_sum (l := L) (f := Bill.work) (g := fun z => 2^a*z.weight) h
  rw [List.sum_map_mul_left] at hh
  have he := hh.trans (Nat.mul_le_mul_left (2^a) hs)
  rw [← mul_assoc,← pow_add] at he
  have hw := Nat.le_mul_of_pos_left w (Nat.pow_pos (n := a+E) (by decide : 0 < 2))
  rw [pow_succ,mul_right_comm]
  omega

end Levels

end FrameTree

end Mixed
end GI.LogSquared.Positions
end

