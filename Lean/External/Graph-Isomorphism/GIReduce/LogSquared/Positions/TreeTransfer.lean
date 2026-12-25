module

public import GIReduce.LogSquared.Positions.TreePrice

@[expose] public section

/-!
# Passing from a sum of prime dimensions to the weight of every new invocation
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace FrameTree
namespace Levels

theorem sum_squares {Y : Type} (L : List Y) (f : Y → ℕ) :
    (L.map (fun y => f y ^ 2)).sum ≤ (L.map f).sum ^ 2 := by
  induction L with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons,List.sum_cons]
    nlinarith [Nat.zero_le (f y*(l.map f).sum)]

theorem transfer {Y : Type} (L : List Y) (record : Y → Bill) (dim : Y → ℕ) (d a n : ℕ)
    (hsize : (L.map dim).sum ≤ 2^d * n)
    (hwidth : ∀ z ∈ L, (record z).weight ≤ dim z ^ 2 * 2^a) :
    ((L.map record).map Bill.weight).sum ≤ 2^(2*d) * (n^2 * 2^a) := by
  rw [List.map_map]
  refine (List.sum_le_sum hwidth).trans ?_
  rw [List.sum_map_mul_right,← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ ((sum_squares L dim).trans
    ((Nat.pow_le_pow_left hsize 2).trans_eq ?_))
  rw [mul_pow,← pow_mul,Nat.mul_comm d 2]

def envelope (q j : ℕ) := q / 2^j

theorem halves (q j : ℕ) : 2*envelope q (j+1) ≤ envelope q j := by
  rw [envelope,envelope,pow_succ,← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

theorem dominates {a u j B U : ℕ} (ha : a ≤ B*u) (h : 2^j*u ≤ U) :
    a ≤ envelope (B*U) j := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  calc
    a*2^j ≤ B*u*2^j := Nat.mul_le_mul_right _ ha
    _ = B*(2^j*u) := by ring
    _ ≤ B*U := Nat.mul_le_mul_left _ h

end Levels

end FrameTree

end Mixed
end GI.LogSquared.Positions
end

