module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Cut

@[expose] public section

/-!
# The ordinary stage always has a full right input

On selected charts the emitted question appends its residual list on
both sides. A cheap chart instead uses the original right input. The
argument tolerates arbitrary answers at earlier stages.
-/

namespace GI.Abelian.Preliminary.Cover

open GI.Service GI.Faithful Subgroup

variable {H : Type} [Group H] {n : ℕ}

theorem Linked.ordinary_full (l : Linked H n) (S T : GeneratorCoset H)
    (f : ∀ s : Stage H H H, s.Reply) (z : Test H)
    (hz : .ordinary z ∈ (l.dialogue S T).requests f) :
    listGroup l.residual ≤ listGroup z.right.generators := by
  rw [Linked.dialogue,Query.requests,List.mem_cons] at hz
  rcases hz with h|h
  · cases h
  generalize filter l.action T l.u l.faithful (f (.matching (question l.action l.matched T))) = v at h
  cases v with
  | none =>
    change Stage.ordinary z ∈ ([] : List (Stage H H H)) at h
    cases h
  | some b =>
    rw [Linked.next,Query.requests,List.mem_cons] at h
    rcases h with he|he
    · cases he
      change _ ≤ listGroup (b.generators ++ l.residual)
      rw [listGroup_append]
      exact le_sup_right
    generalize l.finish S b (f (.ordinary (question l.residual S b))) = v at he
    cases v <;> simp [close,Query.requests] at he

namespace Chart

variable {Q I G : Type} [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    {C : Chart H Q I n} {K : I → Type} [∀ i, Group (K i)] {q : H →* G}
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)

include h

theorem Valid.ordinary_full (r : Request H) (M : Lifts C.top r.left) (hr : r.Full q)
    (s : C.Lists) (f : ∀ z : Stage H H H, z.Reply) (z : Test H)
    (hz : .ordinary z ∈ (C.run s r M).requests f) :
    listGroup C.relations ≤ listGroup z.right.generators := by
  rw [run] at hz
  rw [relations]
  cases hs : C.selected with
  | true =>
    rw [ite_eq_left hs] at hz
    rw [ite_eq_left rfl]
    exact Linked.ordinary_full (linked r C.top M C.clip (s.action C) C.residual (s.centers C)
      C.view C.rows) (firstCopy r) r.second f z hz
  | false =>
    rw [ite_eq_right (by simp [hs])] at hz
    change Stage.ordinary z ∈ ([.ordinary ⟨firstCopy r,r.second⟩] : List (Stage H H H)) at hz
    rw [List.mem_singleton] at hz
    cases hz
    rw [ite_eq_right (by decide),h.denominator]
    exact (r.full_iff q).mp hr

end Chart

end GI.Abelian.Preliminary.Cover
