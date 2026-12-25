module

public import GIReduce.LogSquared.Positions.BlockLayer

@[expose] public section

/-!
# Summing semisimple and affine child dimensions across adaptive grades
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy FrameTree.Levels
variable {F E : Type} [Field F] [Group E] {N : Subgroup E} [N.Normal]

variable {b m : ℕ} (hb : ∀ L : Subgroup E, Periods (L ⧸ N.subgroupOf L) b)

include hb in
theorem one_grade (d : Grade F N) (h : d.Fits m) :
    squares d.budget ≤ (b+4)*d.dim^2 ∧ ∀ n ∈ d.budget, n ≤ d.dim ∨ n ≤ m := by
  obtain ⟨hp,hn⟩ := Grade.line_price h
  constructor
  · have hs : squares d.semi ≤ b*d.dim^2 :=
      scheduled_squares _ _ _ _ (hb d.L) h.ranks h.blocks
    rw [Grade.budget,add_mul]
    exact (show squares (d.semi ++ d.line) = squares d.semi + squares d.line by
      simp only [squares,List.map_append,List.sum_append]).le.trans (Nat.add_le_add hs hp)
  · intro n hn'
    rcases List.mem_append.mp hn' with he | he
    · exact Or.inl (scheduled_size d.centers d.quotient d.shape d.labels h.ranks h.blocks n he)
    exact Or.inr (hn n he)

variable (ds : List (Grade F N)) (hf : ∀ d ∈ ds, d.Fits m) (hm : (ds.map Grade.dim).sum ≤ m)

include hb hf hm in
theorem all_grades :
    squares (ds.flatMap Grade.budget) ≤ (b+4)*m^2 ∧
      ∀ n ∈ ds.flatMap Grade.budget, n ≤ m := by
  constructor
  · have he := squares_flat id ds Grade.budget
    simp only [List.map_id] at he
    rw [he]
    refine (List.sum_le_sum (l := ds) (fun d hd => (one_grade hb d (hf d hd)).1)).trans ?_
    rw [List.sum_map_mul_left]
    have hs := sum_squares (ds.map Grade.dim) id
    simp only [List.map_map,Function.comp_def,id_eq] at hs
    exact Nat.mul_le_mul_left _ (hs.trans (Nat.pow_le_pow_left hm 2))
  · intro n hn
    obtain ⟨d,hd,he⟩ := List.mem_flatMap.mp hn
    have hl : d.dim ≤ m := (List.le_sum_of_mem (List.mem_map_of_mem (f := Grade.dim) hd)).trans hm
    exact ((one_grade hb d (hf d hd)).2 n he).elim (fun h => h.trans hl) id

end Blocks

end Mixed
end GI.LogSquared.Positions
end

