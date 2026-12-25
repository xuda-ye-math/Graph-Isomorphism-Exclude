module

public import GIReduce.LogSquared.Positions.TreeTransfer

@[expose] public section

/-!
# Counting positive occurrences and every dimension in a list of invocations
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace FrameTree
namespace Levels

def squares (l : List ℕ) := (l.map (fun d => d^2)).sum

def report (q w : ℕ) (l : List ℕ) : Bill := ⟨q,w,squares l⟩

theorem list_bound (l : List ℕ) :
    (l.filter (fun d => decide (0 < d))).length ≤ squares l ∧
      ∀ d ∈ l, d^2 ≤ squares l := by
  induction l with
  | nil => simp [squares]
  | cons d l ih =>
    have hl : squares (d :: l) = d^2 + squares l := rfl
    rw [hl]
    constructor
    · rw [List.filter_cons]
      split
      · rename_i hp
        have := Nat.pow_pos (n := 2) (of_decide_eq_true hp)
        rw [List.length_cons]
        omega
      · exact ih.1.trans (Nat.le_add_left _ _)
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|h
      · exact Nat.le_add_right _ _
      · exact (ih.2 k h).trans (Nat.le_add_left _ _)

theorem bill_sum {Y : Type} (l : List Y) (q w : Y → ℕ) (dims : Y → List ℕ) :
    ((l.map (fun y => report (q y) (w y) (dims y))).map Bill.work).sum =
      squares (l.flatMap dims) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.flatMap_cons]
    simp only [report,squares,List.map_append,List.sum_append]

theorem occurrences {m E k r B W c n q w : ℕ} (l : List ℕ)
    (h : Run m E k (report q w l))
    (hq : q ≤ B*r^2*W) (hk : k ≤ Nat.clog 2 r)
    (he : E ≤ B*(W/r.sqrt + 1)) (hw : w ≤ n^2*2^(c*W)) :
    let limit := n^2 * 2^((constant m B+c)*(W+r^2))
    (l.filter (fun d => decide (0 < d))).length ≤ limit ∧ ∀ d ∈ l, d^2 ≤ limit := by
  have hl := iterations h hq hk he hw
  exact ⟨(list_bound l).1.trans hl,fun d hd => ((list_bound l).2 d hd).trans hl⟩

end Levels

end FrameTree

end Mixed
end GI.LogSquared.Positions
end

