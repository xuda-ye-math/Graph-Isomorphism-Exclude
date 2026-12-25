module

public import GIReduce.LogSquared.Positions.TreePassiveRecorded

@[expose] public section

/-!
# Simultaneously bound every recorded dimension and the number of visits
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open FrameTree FrameTree.Levels

variable {main : CFSG} {E k : ℕ} {c : Census} (h : Recorded main E k c)
include h

theorem Recorded.positive : ∀ d ∈ c.dimensions, 0 < d := by
  induction h with
  | terminal hd hw =>
    intro d h
    obtain rfl := List.mem_singleton.mp h
    exact hd
  | tree h s x actual ht hq N transfer contract run ih =>
    intro d hd
    obtain ⟨e,he,hv⟩ := List.mem_flatMap.mp hd
    cases e with
    | enter w =>
      obtain rfl := List.mem_singleton.mp hv
      exact (x.visits _ he).1
    | terminal => exact False.elim (List.not_mem_nil hv)
    | residual w t =>
      obtain ⟨u,hu,hd⟩ := List.mem_flatMap.mp hv
      exact ih _ he u hu d hd

variable {r B W b n : ℕ} (hq : c.mass ≤ B*r^2*W) (hk : k ≤ Nat.clog 2 r)
    (he : E ≤ B*(W/r.sqrt + 1)) (hw : c.weight ≤ n^2*2^(b*W))
include hq hk he hw

theorem Recorded.squares_bound :
    squares c.dimensions ≤ n^2 * 2^((constant Test.familyCap B+b)*(W+r^2)) := by
  refine h.total.trans ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    (price_bound Test.familyCap hq hk he)) hw).trans ?_)
  rw [mul_left_comm,← pow_add,add_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _))

theorem Recorded.count :
    let limit := n^2 * 2^((constant Test.familyCap B+b)*(W+r^2))
    c.dimensions.length ≤ limit ∧ ∀ d ∈ c.dimensions, d^2 ≤ limit := by
  have hs := h.squares_bound hq hk he hw
  have hl := list_bound c.dimensions
  rw [List.filter_eq_self.mpr (fun d hd => decide_eq_true (h.positive d hd))] at hl
  exact ⟨hl.1.trans hs,fun d hd => (hl.2 d hd).trans hs⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

