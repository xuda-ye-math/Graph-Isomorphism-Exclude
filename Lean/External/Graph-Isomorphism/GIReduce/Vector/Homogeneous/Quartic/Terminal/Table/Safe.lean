module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Pair
public import GIReduce.Table.Quartic.Pairs

@[expose] public section

/-!
# Passing from valid quotient traces to ordinary traces

A continuation may rely on membership in every full fiber established
by the preceding computation. No premise about unused replies is needed.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables GI.Tables.Fixed

variable {G L H α β : Type} [Group G] [Group L] [Group H] {k s : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}

def Safe (μ : G →* L) (q : Cmd R r t α) : Prop :=
  ∀ f : Replies R r t, (∀ w ∈ q.requests f, Projected s μ w.val (f w)) → Valid f q

namespace Safe

theorem done (a : α) : Safe μ (R := R) (r := r) (t := t) (.done a) :=
  fun _ _ _ h => False.elim (List.not_mem_nil h)

theorem charge {a : ℕ} {q : Cmd R r t α} (h : Safe μ q) : Safe μ (.charge a q) := h

theorem bind {q : Cmd R r t α} {next : α → Cmd R r t β} (h : Safe μ q)
    (hn : ∀ f, Valid f q → Safe μ (next (q.run f))) : Safe μ (q.bind next) := by
  intro f hf
  rw [Query.requests_bind,List.forall_mem_append] at hf
  have hq := h f hf.1
  exact (valid_bind f _ _).mpr ⟨hq,hn f hq f hf.2⟩

theorem post {q : Cmd R r t α} {next : α → β} (h : Safe μ q) :
    Safe μ (q.bind fun a => .done (next a)) :=
  h.bind fun _ _ => done _

theorem fill {I : Type} [DecidableEq I] {initial : α} {call : I → Cmd R r t α} {l : List I}
    (h : ∀ i, Safe μ (call i)) : Safe μ (Collect.fill initial call l) := by
  intro f hf w hw
  rw [Collect.requests] at hf hw
  obtain ⟨i,hi,hw⟩ := List.mem_flatMap.mp hw
  exact h i f (fun z hz => hf _ (List.mem_flatMap.mpr ⟨i,hi,hz⟩)) w hw

theorem meet (R : Numbered k s G) (hk : 1 ≤ k) (r : Rates) (t : Tables.Input G)
    {a b : Answer G} (ha : Stable μ.ker (GeneratorCoset.interpret a).solutions)
    (hb : Stable μ.ker (GeneratorCoset.interpret b).solutions) :
    Safe μ (Pair.meet R hk r t a b) := by
  cases a <;> cases b <;> try exact charge (done _)
  rename_i a b
  intro f hf w hw
  apply (hf w hw).good
  simp only [Pair.meet,Pair.send,Query.requests,List.mem_singleton] at hw
  subst w
  exact pair_full hk a b ((stable_iff _ _).mp ha _ rfl) ((stable_iff _ _).mp hb _ rfl)

theorem conjunction (R : Numbered k s G) (hk : 1 ≤ k) (r : Rates) (t : Tables.Input G)
    (l : List (Answer G)) (h : ∀ a ∈ l, Stable μ.ker (GeneratorCoset.interpret a).solutions) :
    Safe μ (Listed.conjunction R r t hk l) := by
  induction l with
  | nil => exact charge (done _)
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [Listed.conjunction]
    refine (ih h.2).bind fun f hf => meet _ _ _ _ h.1 ?_
    rw [show _ = _ from Listed.conjunction_exact R r t hk f xs hf]
    exact stable_all _ h.2

theorem impose (S : Scope R H) (hk : 1 ≤ k) (r : Rates) (t : Tables.Input G)
    (hi : μ.ker ≤ S.embed.range) (l : List (Answer H))
    (h : ∀ a ∈ l, Stable (μ.ker.comap S.embed) (GeneratorCoset.interpret a).solutions) :
    Safe μ (S.impose r t hk l) := by
  refine charge (post (conjunction R hk r t _ ?_))
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  rw [S.send_exact]
  rintro _ v ⟨x,hx,rfl⟩ hv
  obtain ⟨y,rfl⟩ := hi hv
  refine ⟨y*x,?_,map_mul _ _ _⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact Orbit.start_exact _ _
  exact h z hz hx hv

end Safe
end GI.Vector.Homogeneous.Terminal
