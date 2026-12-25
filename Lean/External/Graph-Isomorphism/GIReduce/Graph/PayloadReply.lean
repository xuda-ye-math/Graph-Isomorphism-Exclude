module

public import GIReduce.Graph.RequestBounds

@[expose] public section

/-!
# Exact lifting of a list of numbered solutions

The list on the wire includes both permutation actions. Its order and
all repetitions are preserved when it is interpreted in the abstract
stabilizer. In particular the cost bound on the number of generators
survives conversion without a new search.
-/

namespace GI.Graph

theorem map_list_inside {G H : Type*} [Group G] [Group H] (f : G →* H) (xs : List H)
    (h : ∀ x ∈ xs, x ∈ f.range) : ∃ ys : List G, ys.map f = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨y, rfl⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ys, hy⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    exact ⟨y :: ys, by simp [hy]⟩

theorem lift_exact_list {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f)
    (xs : List H) (h : listGroup xs = f.range) :
    ∃ ys : Generators G, ys.elems.map f = xs := by
  obtain ⟨ys, eq⟩ := map_list_inside f xs (by
    intro x hx
    rw [← h]
    exact Subgroup.subset_closure hx)
  have gen : listGroup ys = ⊤ := by
    apply Subgroup.map_injective hf
    rw [← listGroup_map, eq, h, Subgroup.map_top]
  exact ⟨⟨ys, gen⟩, eq⟩

namespace Payload

abbrev Items (w : Payload) := List (PermPair w.p w.x)

def FaithfulFirst (w : Payload) : Prop :=
  ∀ a ∈ listGroup w.body.1, ∀ b ∈ listGroup w.body.1, a.1 = b.1 → a = b

def output (w : Payload) (xs : w.Items) : Bits :=
  (pairCodec w.p w.x).list.put xs

theorem output_injective (w : Payload) : Function.Injective w.output :=
  (pairCodec w.p w.x).list.injective

end Payload

namespace Request

variable {d : Nat} (q : Request d)

theorem first_injective : q.payload.FaithfulFirst := by
  intro a ha b hb he
  rw [q.generated] at ha hb
  obtain ⟨g, rfl⟩ := ha
  obtain ⟨k, rfl⟩ := hb
  have eq : g = k := q.injective ((Finite.equivFin q.P).permCongrHom.injective he)
  rw [eq]

theorem reply_exists (xs : q.payload.Items) (h : listGroup xs = q.payload.answer) :
    ∃ r : Reply q, q.numberedReply r = xs := by
  let K := q.action.colorStabilizer q.string
  let f := q.paired.comp K.subtype
  have eq : listGroup xs = f.range := by
    rw [h, MonoidHom.range_comp, Subgroup.subtype_range, q.map_answer]
  exact lift_exact_list f (q.paired_injective.comp K.subtype_injective) xs eq

theorem numberedReply_injective : Function.Injective q.numberedReply := by
  rintro ⟨xs,hxs⟩ ⟨ys,hys⟩ e
  have hxy : xs = ys :=
    (List.map_injective_iff.mpr
      (q.paired_injective.comp (q.action.colorStabilizer q.string).subtype_injective)) e
  subst ys
  rfl

theorem replyBits_injective : Function.Injective (replyBits q) :=
  (Payload.output_injective q.payload).comp q.numberedReply_injective

theorem reply_iff (xs : q.payload.Items) :
    (∃! r : Reply q, replyBits q r = q.payload.output xs) ↔ listGroup xs = q.payload.answer := by
  constructor
  · rintro ⟨r, e, _⟩
    have eq : q.numberedReply r = xs := (Payload.output_injective q.payload) e
    rw [← eq, q.numberedReply_exact]
  · intro h
    obtain ⟨r, e⟩ := q.reply_exists xs h
    have bitEq : replyBits q r = q.payload.output xs := congrArg q.payload.output e
    exact ⟨r, bitEq, fun _ he => q.replyBits_injective (he.trans bitEq.symm)⟩

end Request
end GI.Graph
