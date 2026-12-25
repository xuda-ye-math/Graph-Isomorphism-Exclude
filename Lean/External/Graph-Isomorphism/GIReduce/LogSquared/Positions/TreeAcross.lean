module

public import GIReduce.LogSquared.Positions.TreeTraceList

@[expose] public section

/-!
# Intersect the accumulated batch conditions in their common ambient group
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
namespace Across
open Coupling GI.Tables.Subset
variable {G I : Type} [Group G] (P : I → Set G) (l : List I)

def condition := {g | ∀ i ∈ l, g ∈ P i}

def store (i : I) (r : Stack.Reply (P i)) := r.answer

abbrev Saved := Query.Saved (store P) id l

variable (r : Saved P l) (s : List G) (hs : listGroup s = ⊤)
    (meet : ∀ q : Pair G, q.Reply)

def branch := combine (whole s) (r.data.map Prod.snd)

theorem branch_count : ((branch P l r s).requests meet).length ≤ l.length :=
  (combine_count meet _ _).trans_eq ((List.length_map _).trans r.length)

include hs in
theorem branch_exact : answers ((branch P l r s).run meet) = condition P l := by
  ext g
  rw [branch,combine_iff,whole_correct hs,and_iff_right (Set.mem_univ _)]
  constructor
  · intro h i hi
    obtain ⟨a,ha⟩ := r.get hi
    have he : g ∈ answers a.answer := h _ (List.mem_map_of_mem (f := Prod.snd) ha)
    exact a.sound ▸ he
  · intro h b hb
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
    obtain ⟨a,he⟩ := r.valid _ hz
    have hi : z.1 ∈ l := r.keys ▸ List.mem_map_of_mem hz
    rw [← he,store,a.sound]
    exact h z.1 hi

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G] (D : Service.Domain G X)

include hs in
def result : Stack.Reply (condition P l) := by
  let _ := Finite.of_injective _ D.faithful
  exact ⟨BudgetTest.shorten D.member ((branch P l r s).run meet),
    (BudgetTest.shorten_exact _ D.member_iff _).trans (branch_exact P l r s hs meet),
    BudgetTest.shorten_limit _ D.member_iff _⟩

include hs in
def execute : Query (fun i => Stack.Reply (P i)) (Stack.Reply (condition P l)) :=
  (Query.gather (store P) id l).bind fun a => .done (result P l a s hs meet D)

theorem requests (f : ∀ i, Stack.Reply (P i)) :
    (execute P l s hs meet D).requests f = l := by
  simp only [execute,Query.requests_bind,Query.gather_requests,List.map_id,Query.requests,
    List.append_nil]

end Across
end Batch

end Mixed
end GI.LogSquared.Positions
end

