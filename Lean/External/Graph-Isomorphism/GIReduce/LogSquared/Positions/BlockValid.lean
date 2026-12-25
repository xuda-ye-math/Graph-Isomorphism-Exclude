module

public import GIReduce.LogSquared.Positions.BlockCertificate

@[expose] public section

/-!
# A frame plan with recorded batches has the required local cost and dimension bounds
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open FrameTree

variable {G I X : Type} [Group G] [DecidableEq I] [Fintype I] {A : Named G I}
    (P : Plan A X)

def RecordedCalls : Prop := ∀ x q, q ∈ P.calls x →
  Recorded (P.dim x) (∑ i ∈ q.1.1, P.c i) (q.2.map P.dim)

variable (h : RecordedCalls P)

include h in
theorem valid (stop : ∀ x, P.amount x ≤ P.M → P.calls x = [])
    (issued : ∀ x, ((P.calls x).map Prod.fst).Sublist (P.schedule x))
    (delete : ∀ x q, q ∈ P.calls x → ∀ y ∈ q.2, P.active y = P.active x \ q.1.1) :
    P.Valid := by
  refine ⟨stop,issued,delete,fun x q hq => ?_⟩
  have hs := (recorded_price (h x q hq)).1
  simpa only [Levels.squares,List.map_map,Function.comp_def] using hs

omit [DecidableEq I] in
include h in
theorem child_size {x y : X} (hy : y ∈ P.children x) : P.dim y ≤ P.dim x := by
  obtain ⟨q,hq,he⟩ := List.mem_flatMap.mp hy
  exact (recorded_price (h x q hq)).2 _ (List.mem_map_of_mem he)

end Blocks

end Mixed
end GI.LogSquared.Positions
end

