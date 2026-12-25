module

public import GIReduce.LogSquared.Positions.TreeRowWork

@[expose] public section

/-!
# Account for the complete list of adaptive children, preserving repeated requests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open FrameTree.Levels
namespace Work
variable {α I : Type} {A : I → Type} (z : ∀ i, Work (A i)) (f : ∀ a, ReplyAt z a)

theorem child_dims (i : I) :
    ((resolve z i).requests f).map (sizeAt z) =
      (z i).dims (Query.induced (tag z i) f) := by
  rw [resolve,Query.requests_substitute,dims]
  generalize (z i).plan.requests _ = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,ih]
    rfl

theorem join_dims (p : Query A α) :
    (join z p).dims f = (p.requests (Query.induced (resolve z) f)).flatMap
      (fun i => (z i).dims (Query.induced (tag z i) f)) := by
  simp only [join,dims,Query.requests_substitute,List.map_flatMap]
  exact congrArg (fun g => List.flatMap g (p.requests (Query.induced (resolve z) f)))
    (funext (child_dims z f))

theorem many {m c : ℕ} (h : ∀ i, (z i).Priced m c) (l : List I) :
    let ds := l.flatMap fun i => (z i).dims (Query.induced (tag z i) f)
    squares ds ≤ l.length*c ∧ ∀ n ∈ ds, n ≤ m := by
  induction l with
  | nil => exact ⟨Nat.zero_le _,fun n hn => False.elim (List.not_mem_nil hn)⟩
  | cons i l ih =>
    obtain ⟨ha,hb⟩ := h i (Query.induced (tag z i) f)
    dsimp only at ih ⊢
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    constructor
    · simp only [FrameTree.Levels.squares,List.map_append,List.sum_append]
      exact Nat.add_le_add ha ih.1
    · exact fun n hn => (List.mem_append.mp hn).elim (hb n) (ih.2 n)

theorem join_price (p : Query A α) {m c n : ℕ}
    (h : ∀ i, (z i).Priced m c) (hn : ∀ r, (p.requests r).length ≤ n) :
    (join z p).Priced m (n*c) := by
  intro g
  rw [join_dims z g]
  obtain ⟨ha,hb⟩ := many z g h (p.requests (Query.induced (resolve z) g))
  exact ⟨ha.trans (Nat.mul_le_mul_right _ (hn _)),hb⟩

end Work
end Batch

end Mixed
end GI.LogSquared.Positions
end

