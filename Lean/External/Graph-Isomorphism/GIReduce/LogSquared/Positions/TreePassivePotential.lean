module

public import GIReduce.LogSquared.Positions.TreePassiveReach

@[expose] public section

/-!
# One-step induction on actual complementary requests over changing index types
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open FrameTree
variable {I J : Type} [Fintype I] [DecidableEq I]

def potential (b d c₀ : ℕ) (c u : I → ℕ) (M : ℕ) :=
  2^((b+1)*depth u Finset.univ M) * mass d c₀ c Finset.univ

theorem potential_step (b d c₀ : ℕ) (c u : I → ℕ) (M : ℕ)
    (batch : J → Finset I) (dim : J → ℕ) (cs : List J)
    (hs : (cs.map (childCost batch dim c₀ c)).sum ≤ 2^b * mass d c₀ c Finset.univ)
    (hd : ∀ j ∈ cs, depth u (Finset.univ \ batch j) M < depth u Finset.univ M) :
    mass d c₀ c Finset.univ +
      (cs.map (fun j => potential b (dim j) c₀ (rest (batch j) c) (rest (batch j) u) M)).sum ≤
      potential b d c₀ c u M := by
  unfold potential
  cases h : depth u Finset.univ M with
  | zero =>
    have hn : cs = [] := by
      by_contra he
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ he
      exact Nat.not_lt_zero _ (h ▸ hd j hj)
    simp [hn]
  | succ n =>
    let z := 2^((b+1)*n)
    have hz : 1 ≤ z*2^b := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    refine (Nat.add_le_add (Nat.le_mul_of_pos_left _ hz) ((List.sum_le_sum
      (g := fun j => z * childCost batch dim c₀ c j) ?_).trans (show _ ≤ z * (2^b * mass d c₀ c Finset.univ) from ?_))).trans_eq ?_
    · intro j hj
      rw [rest_mass,rest_depth]
      have ht := hd j hj
      rw [h] at ht
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ ht)))
    · rw [List.sum_map_mul_left]
      exact Nat.mul_le_mul_left z hs
    · rw [Nat.mul_succ,pow_add,pow_succ 2 b]
      unfold z
      ring

end Passive

end Mixed
end GI.LogSquared.Positions
end

