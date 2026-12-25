module

public import GIReduce.LogSquared.Positions.TreeBatchRun

@[expose] public section

/-!
# Retain the ordered pair tags when a whole batch becomes one child computation
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open FrameTree.Levels
namespace Work
variable {α Y I : Type} {A : I → Type} (z : ∀ i, Work (A i)) (f : ∀ j, ReplyAt z j)
    (allow : I → List Y) (m : ℕ) (price : Y → ℕ)

theorem actual_eq (i : I) :
    actual z f i = ((z i).plan.requests (Query.induced (tag z i) f)).map (Sigma.mk i) := by
  rw [actual,resolve,Query.requests_substitute]
  generalize (z i).plan.requests _ = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,ih]
    rfl

def annotate (i : I) (q : Y × List (z i).Job) : Y × List (JobAt z) :=
  (q.1,q.2.map (Sigma.mk i))

theorem annotate_trace (i : I) (h : (z i).Traced (allow i) m price) :
    ∃ l : List (Y × List (JobAt z)), (l.map Prod.fst).Sublist (allow i) ∧
      l.flatMap Prod.snd = actual z f i ∧
      ∀ q ∈ l, squares (q.2.map (sizeAt z)) ≤ price q.1 ∧ ∀ j ∈ q.2, sizeAt z j ≤ m := by
  obtain ⟨l,ho,he,hc⟩ := h (Query.induced (tag z i) f)
  refine ⟨l.map (annotate z i),?_,?_,?_⟩
  · rw [List.map_map]
    exact ho
  · rw [actual_eq,← he,List.map_flatMap,List.flatMap_map]
    rfl
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hs,hn⟩ := hc a ha
    constructor
    · rw [annotate]
      simp only [List.map_map]
      exact hs
    · intro j hj
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
      exact hn b hb

end Work
end Batch

end Mixed
end GI.LogSquared.Positions
end

