module

public import GIReduce.Auxiliary.SingleExponential.Split
public import GIReduce.Position.Budget.VectorCell

@[expose] public section

/-!
# Ordered responses of the mixed span dialogue

The permanent list contains a failure flag for every failed tail. Its
positive subsequence is exactly the list consumed by the semantic span
merger. Any two correct generated-subgroup tests give identical output
lists after the final compression.
-/

namespace GI.Position.Batches.Context

open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport BudgetTest

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) (M : Subgroup H) (U W : Submodule F V) (z : H)
  (K : Subgroup H) (hk : K ≤ M) (test : List M → M → Bool) (ok : MembershipSpec test)
  (member : M → Bool) (hm : ∀ g, member g ↔ g ∈ K.comap M.subtype)
  (s : List M) (cap : ℕ) [Finite M] (hs : listGroup s = ⊤)
  (hi : (K.comap M.subtype).index ≤ cap)
  (g : ∀ u, D.SpanReply K U W u)

omit [Finite M] in
private theorem placed_filter (l : List M) :
    (l.map fun r => (r,D.savePart M U W z K hk r (g (r.val*z)))).flatMap Prod.snd =
      (l.map fun r => Result.shift (Subgroup.inclusion hk) r (g (r.val*z)).answer).filterMap id := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.map_cons,List.flatMap_cons,List.map_cons,List.filterMap_cons,ih]
    simp only [savePart,Coupling.placed,Result.shift,id_eq]
    cases (g (r.val*z)).answer <;> rfl

theorem auxiliary_run :
    ((D.auxiliary M U W z K hk test ok member hm s cap hs hi).run g).answer =
      shorten test (GeneratorCoset.merge
        ((tails (K.comap M.subtype) member hm s cap).map
          fun r => Result.shift (Subgroup.inclusion hk) r (g (r.val*z)).answer)) := by
  simp only [auxiliary,Query.run_substitute,spanPlan,Query.run_bind,Query.run,
    spans,Query.gather_run,Query.induced,Query.run_request,id_eq]
  rw [D.placed_filter M U W z K hk g]
  rfl

theorem auxiliary_tails :
    ((D.auxiliary M U W z K hk test ok member hm s cap hs hi).requests g) =
      (tails (K.comap M.subtype) member hm s cap).map (fun r => r.val*z) := by
  rw [auxiliary,Query.requests_substitute,D.spanPlan_requests]
  simp only [Query.requests_request,← List.map_eq_flatMap]

theorem same_membership {A : Type*} [Group A] {f g : List A → A → Bool}
    (hf : MembershipSpec f) (hg : MembershipSpec g) : f = g := by
  funext l x
  exact Bool.eq_iff_iff.mpr ((hf l x).trans (hg l x).symm)

end GI.Position.Batches.Context
