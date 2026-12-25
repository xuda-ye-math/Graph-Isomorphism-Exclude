module

public import GIReduce.LogSquared.Positions.BlockRequests

@[expose] public section

/-!
# The cost of all field identifications for one ordered pair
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

def dimensions (L : List (Request I H)) := L.map (fun t => P.child t.1)

omit [DecidableEq I] in
theorem child_le (i : I) (h : P.left i ≤ P.width i) : P.child i ≤ P.size i :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

omit [DecidableEq I] in
theorem same_size {i j : I} (h : P.run i j) : P.size i = P.size j := by
  obtain ⟨ha,hb,hc,_⟩ := of_decide_eq_true h
  rw [Shape.size,Shape.size,ha,hb,hc]

theorem pair_squares (i j : I) {b : ℕ} (hb : Periods H b) (h : P.left i ≤ P.width i) :
    squares (dimensions P (pair D s P i j)) ≤ b * (P.size i * P.size j) := by
  unfold pair
  split
  · rename_i hr
    rw [dimensions,squares,List.map_map,List.map_map]
    change ((reps D i j s).map (fun _ => P.child i ^ 2)).sum ≤ _
    rw [List.map_const',List.sum_replicate,smul_eq_mul]
    rw [← same_size P hr,← sq]
    exact Nat.mul_le_mul (reps_bound D i j s hb) (Nat.pow_le_pow_left (child_le P i h) _)
  · exact Nat.zero_le _

variable {X Y : Type*}

theorem squares_flat (d : Y → ℕ) (l : List X) (f : X → List Y) :
    squares ((l.flatMap f).map d) =
      (l.map (fun x => squares ((f x).map d))).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,← ih]
    simp only [squares,List.map_append,List.sum_append]

end Blocks

end Mixed
end GI.LogSquared.Positions
end

