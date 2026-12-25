module

public import GIReduce.Position.Budget.SpanCover

@[expose] public section

/-!
# A bounded auxiliary dialogue before any recursive vector calls

Right coset enumeration uses a subgroup membership test. The output
of the merge is compressed using membership in a generated subgroup.
Both tests can use sifting on a faithful permutation representation.
-/

namespace GI.Position.BudgetTest

open GI.FiniteAlgebra.Transport

variable {M : Type*} [Group M] (test : List M → M → Bool) (ok : MembershipSpec test)
  (q : Option (GeneratorCoset M))

def shorten := q.map fun a => (⟨compressWith test a.generators,a.rep⟩ : GeneratorCoset M)

include ok in
theorem shorten_exact : answers (shorten test q) = answers q := by
  cases q with
  | none => rfl
  | some a =>
    change RightSet (listGroup (compressWith test a.generators)) a.rep = RightSet (listGroup a.generators) a.rep
    rw [listGroup_compressWith ok]

include ok in
theorem shorten_limit [Finite M] : Short (shorten test q) := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp ha
  exact (compressWith_order ok b.generators).trans (Subgroup.card_le_card_group _)

end GI.Position.BudgetTest

namespace GI.Position.Batches.Context

open Module GI.FiniteAlgebra.Transport BudgetTest

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) (M : Subgroup H) (U W : Submodule F V) (z : H)

variable (K : Subgroup H) (hk : K ≤ M) (test : List M → M → Bool) (ok : MembershipSpec test)
    (member : M → Bool) (hm : ∀ g, member g ↔ g ∈ K.comap M.subtype)
    (s : List M) (cap : ℕ) [Finite M] (hs : listGroup s = ⊤) (hi : (K.comap M.subtype).index ≤ cap)

def spanPlan : Query (D.Part M U W z K) (D.SpanReply M U W z) :=
  let rs := tails (K.comap M.subtype) member hm s cap
  let coverage := (tails_spec _ member hm s cap hs hi).2
  (Query.gather (D.savePart M U W z K hk) id rs).bind fun A =>
    let raw := GeneratorCoset.mergeSuccesses (D.spans M U W z K hk rs A)
    .done ⟨shorten test raw,(shorten_exact test ok raw).trans
      (D.mergeSpans M U W z K hk rs coverage A),shorten_limit test ok raw⟩

variable (f : ∀ r, D.Part M U W z K r)

theorem spanPlan_requests :
    ((D.spanPlan M U W z K hk test ok member hm s cap hs hi).requests f) =
      tails (K.comap M.subtype) member hm s cap := by
  simp only [spanPlan,Query.requests_bind,Query.gather_requests,List.map_id,Query.requests,
    List.append_nil]

theorem spanPlan_count :
    ((D.spanPlan M U W z K hk test ok member hm s cap hs hi).requests f).length ≤ cap := by
  rw [spanPlan_requests]
  exact (tails_spec _ _ _ _ _ hs hi).1

def auxiliary : Query (D.SpanReply K U W) (D.SpanReply M U W z) :=
  (D.spanPlan M U W z K hk test ok member hm s cap hs hi).substitute
    (fun r : M => Query.request (Reply := D.SpanReply K U W) (r.val*z))

theorem auxiliary_count (g : ∀ u, D.SpanReply K U W u) :
    ((D.auxiliary M U W z K hk test ok member hm s cap hs hi).requests g).length ≤ cap := by
  rw [auxiliary,Query.requests_substitute]
  have h := D.spanPlan_count M U W z K hk test ok member hm s cap hs hi
  simp only [Query.requests_request,← List.map_eq_flatMap,List.length_map]
  exact h _

end GI.Position.Batches.Context
