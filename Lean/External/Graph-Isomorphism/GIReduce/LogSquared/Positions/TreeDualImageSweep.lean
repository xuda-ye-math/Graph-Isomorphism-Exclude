module

public import GIReduce.LogSquared.Positions.TreeDualImageCosets
public import GIReduce.LogSquared.Positions.TreeCutPlan

@[expose] public section

/-!
# A coset sweep with an additive trace bound for the actual branches
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.LogSquared.Coordinates
variable {G : Type} [Group G] (S : Set G) (L : Subgroup G)
    (W : G → Set L) (e : ∀ t x, x ∈ W t ↔ x.val*t ∈ S)
    (rs : List G) (hr : Covers L rs)
variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (hc : TernaryClosed S)

include hc hr e in
def mergeAnswers (u : Query.Saved (shiftAnswer L W) id rs) : Stack.Reply S := by
  let _ := Finite.of_injective _ D.faithful
  let Z := found L W rs u
  have he := found_exact S L W e rs hr u
  have ht : TernaryClosed (⋃ z ∈ Z, z.solutions) := he.symm ▸ hc
  exact ⟨BudgetTest.shorten D.member (GeneratorCoset.mergeSuccesses Z),
    (BudgetTest.shorten_exact _ D.member_iff _).trans
      ((GeneratorCoset.mergeSuccesses_correct Z ht).trans he),
    BudgetTest.shorten_limit _ D.member_iff _⟩

include hc hr e in
def rightSweep : Query (fun t => Stack.Reply (W t)) (Stack.Reply S) :=
  (Query.gather (shiftAnswer L W) id rs).bind fun u =>
    .done (mergeAnswers S L W e rs hr D hc u)

include hc hr e in
theorem sweep_trace (ans : ∀ t, Stack.Reply (W t)) :
    (rightSweep S L W e rs hr D hc).requests ans = rs := by
  simp only [rightSweep,Query.requests_bind,Query.gather_requests,List.map_id,
    Query.requests,List.append_nil]

variable {Q : Type} {R : Q → Type} {fee : Q → ℕ} {a : ℕ}

include hc hr e in
def rightPlan (b : ∀ t, Cut.Plan R fee (W t) a) :
    Cut.Plan R fee S (rs.length*a) where
  program := (rightSweep S L W e rs hr D hc).substitute (fun t => (b t).program)
  bound r := by
    rw [Query.requests_substitute,sweep_trace]
    suffices ∀ l : List G,
        ((l.flatMap fun t => (b t).program.requests r).map fee).sum ≤ l.length*a from this rs
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,
        Nat.succ_mul,Nat.add_comm (_ * _)]
      exact Nat.add_le_add ((b t).bound r) ih

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

