module

public import GIReduce.Table.Fixed.Matrix
public import GIReduce.Table.Fixed.Power.Resize

@[expose] public section

/-!
# Ordinary intersection traces

A trace consists entirely of two-coset intersections on the original
group. Retain the actual operands, so the conclusion applies to the
numbered request and its projected answer as well as the block count.
No condition is imposed on the external replies.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Faithful

variable {G H α β I : Type} [Group G] [Group H] {d s n : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G}

def OnlyPairs (D : Cmd R r t α) : Prop :=
  ∀ (f : Replies R r t) q, q ∈ D.requests f →
    ∃ (hd : 1 ≤ d) (a b : GeneratorCoset G), q.val = (Pair.request hd a b).overBase

namespace OnlyPairs

theorem ordinary {D : Cmd R r t α} (h : OnlyPairs D) (f : Replies R r t) :
    ∀ q ∈ D.requests f, q.val.problem.q = 1 ∧ q.val.extra = noExtra d := by
  intro q hq
  obtain ⟨hd,a,b,he⟩ := h f q hq
  rw [he]
  exact ⟨rfl,rfl⟩

theorem done (z : α) : OnlyPairs (R := R) (r := r) (t := t) (.done z) :=
  fun _ _ h => False.elim (List.not_mem_nil h)

theorem charge {D : Cmd R r t α} {w : ℕ} (h : OnlyPairs D) :
    OnlyPairs (.charge w D) := h

theorem bind {D : Cmd R r t α} {next : α → Cmd R r t β} (h : OnlyPairs D)
    (hn : ∀ z, OnlyPairs (next z)) : OnlyPairs (D.bind next) := by
  intro f q hq
  rw [Query.requests_bind] at hq
  exact (List.mem_append.mp hq).elim (h f q) (hn _ f q)

theorem fill [DecidableEq I] {initial : α} {call : I → Cmd R r t α} {l : List I}
    (h : ∀ i, OnlyPairs (call i)) : OnlyPairs (Collect.fill initial call l) := by
  intro f q hq
  rw [Collect.requests] at hq
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hq
  exact h i f q hi

omit [Group H] in
theorem matrix {call : Fin n → Fin n → Cmd R r t (Answer H)} (h : ∀ i j, OnlyPairs (call i j)) :
    OnlyPairs (Fixed.matrix call) :=
  bind (fill fun ij => h ij.1 ij.2) fun _ => done _

theorem gather {S : Scope R H} {call : Fin n → Cmd R r t (Answer H)}
    (h : ∀ i, OnlyPairs (call i)) : OnlyPairs (S.gather call) :=
  charge (bind (fill h) fun _ => done _)

theorem meet (R : Numbered d s G) (hd : 1 ≤ d) (r : Rates) (t : Tables.Input G)
    (a b : Answer G) : OnlyPairs (Pair.meet R hd r t a b) := by
  cases a <;> cases b <;> try exact charge (done _)
  rename_i a b
  intro f q hq
  simp only [Pair.meet,Pair.send,Query.requests,List.mem_singleton] at hq
  exact ⟨hd,a,b,congrArg Subtype.val hq⟩

theorem conjunction (R : Numbered d s G) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (l : List (Answer G)) : OnlyPairs (Listed.conjunction R r t hd l) := by
  induction l with
  | nil => exact charge (done _)
  | cons a l ih => exact bind ih (meet R hd r t a)

theorem impose (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (l : List (Answer H)) : OnlyPairs (S.impose r t hd l) :=
  charge (bind (conjunction R r t hd _) fun _ => done _)

theorem resize {R' : Numbered d s G} {e : ℕ}
    {h : t.measure R' ≤ (Power.polynomial e).eval (Scales.mk d).P (t.measure R)}
    {D : Cmd R' r t α} (hD : OnlyPairs D) : OnlyPairs (Power.resize R r t e h D) := by
  intro f q hq
  rw [Power.resize_requests] at hq
  obtain ⟨q,hi,rfl⟩ := List.mem_map.mp hq
  exact hD _ q hi

end OnlyPairs
end GI.Tables.Fixed.Quartic
