module

public import GIReduce.LogSquared.Positions.BlockPair

@[expose] public section

/-!
# Both dimension estimates for the actual list of block requests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy FrameTree.Levels
variable {F H I : Type} [Field F] [Group H] (D : Centers F H I)
    [DecidableEq I] [∀ i j, DecidableEq (Iso D i j)] (s : List H)
variable (P : Shape I)
variable (l : List I)

def schedule := dimensions P (calls D s P l)

variable {b m : ℕ} (hb : Periods H b) (hr : ∀ i ∈ l, P.left i ≤ P.width i)
    (hm : (l.map P.size).sum ≤ m)

include hb in
theorem outgoing (i : I) (hi : P.left i ≤ P.width i) :
    squares (dimensions P (l.flatMap (pair D s P i))) ≤ b * (P.size i * (l.map P.size).sum) := by
  rw [dimensions,squares_flat]
  refine (List.sum_le_sum (l := l) (fun j _ => pair_squares D s P i j hb hi)).trans_eq ?_
  rw [List.sum_map_mul_left,List.sum_map_mul_left]

include hb hr hm in
theorem scheduled_squares :
    squares (schedule D s P l) ≤ b * m^2 := by
  rw [schedule,dimensions,calls,squares_flat]
  refine (List.sum_le_sum (l := l) (fun i hi => outgoing D s P l hb i (hr _ hi))).trans ?_
  rw [List.sum_map_mul_left,List.sum_map_mul_right,← sq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)

include hr hm in
theorem scheduled_size (n : ℕ) (hn : n ∈ schedule D s P l) : n ≤ m := by
  obtain ⟨⟨i,j,t⟩,h,rfl⟩ := List.mem_map.mp hn
  have hi := ((calls_iff D s P l i j t).mp h).1
  exact (child_le P i (hr _ hi)).trans
    ((List.le_sum_of_mem (List.mem_map_of_mem (f := P.size) hi)).trans hm)

include hb hr hm in
theorem executed {ds : List ℕ} (hd : ds.Sublist (schedule D s P l)) :
    squares ds ≤ b * m^2 ∧ ∀ n ∈ ds, n ≤ m :=
  ⟨((hd.map _).sum_le_sum (fun _ _ => Nat.zero_le _)).trans
    (scheduled_squares D s P l hb hr hm),
    fun n hn => scheduled_size D s P l hr hm n (hd.subset hn)⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

