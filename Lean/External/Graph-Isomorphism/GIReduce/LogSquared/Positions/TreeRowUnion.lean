module

public import GIReduce.LogSquared.Positions.TreeRowBranches

@[expose] public section

/-!
# Merge only after all rows have been imposed in each branch
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
namespace Schedule
open Coupling
variable {G I : Type} [Group G] {W : RightAction G I} [DecidableEq I]
    (D : Schedule W) (P : G → I → Prop)
variable (M : D.Table P) (meet : ∀ q : Pair G, q.Reply)
variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G]
    (U : Service.Domain G X) (hc : TernaryClosed {g | ∀ i, P g i})

include hc in
def mergeRows : Stack.Reply {g | ∀ i, P g i} := by
  let _ := Finite.of_injective _ U.faithful
  let L := D.successes P M meet
  have he := D.success_exact P M meet
  have ht : TernaryClosed (⋃ z ∈ L, z.solutions) := he.symm ▸ hc
  exact ⟨BudgetTest.shorten U.member (GeneratorCoset.mergeSuccesses L),
    (BudgetTest.shorten_exact _ U.member_iff _).trans
      ((GeneratorCoset.mergeSuccesses_correct L ht).trans he),
    BudgetTest.shorten_limit _ U.member_iff _⟩

include hc in
def gatherRows : Query (Answer (W := W) P) (Stack.Reply {g | ∀ i, P g i}) :=
  (Query.gather (save (W := W) P) id D.asks).bind fun r =>
    .done (D.mergeRows P r meet U hc)

variable (service : ∀ a, Answer (W := W) P a)

theorem requests :
    (D.gatherRows P meet U hc).requests service = D.asks := by
  simp only [gatherRows,Query.requests_bind,Query.gather_requests,Query.requests,
    List.map_id,List.append_nil]

omit [DecidableEq G] in
theorem total_meets :
    (D.reps.flatMap fun t => (D.branch P M t).requests meet).length ≤
      D.reps.length * D.rows.length := by
  suffices ∀ l : List G, (l.flatMap fun t => (D.branch P M t).requests meet).length ≤
      l.length * D.rows.length from this D.reps
  intro l
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (D.branch_count P M meet t)

end Schedule
end Batch

end Mixed
end GI.LogSquared.Positions
end

