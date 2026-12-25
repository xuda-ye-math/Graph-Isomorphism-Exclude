module

public import GIReduce.Table.Orbit.Combine
public import GIReduce.Table.Charges

@[expose] public section

/-!
# Intersecting a list of compressed cells

The empty list imposes no constraint. Each nonempty step adds a
one-block intersection on the original group. Output compression holds
on every trace, so each next question satisfies the same length bound.
-/

namespace GI.Tables.Listed

open GI.Faithful

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)
    (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)

def conjunction : List (Answer G) → One.Dialogue r R t
  | [] => .charge (t.measure R * t.measure R ^ r.operation) (.done (Orbit.start R))
  | x :: xs => (conjunction xs).bind (Pair.meet R hd r t x)

def all (l : List (Answer G)) : Set G :=
  {g | ∀ z ∈ l, g ∈ (GeneratorCoset.interpret z).solutions}

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem conjunction_exact (l : List (Answer G)) (h : Orbit.Valid f (conjunction R r t hd l)) :
    Exact ((conjunction R r t hd l).run f) (all l) := by
  induction l with
  | nil =>
    ext g
    exact iff_of_true (Orbit.start_exact R g) (fun _ h => False.elim (List.not_mem_nil h))
  | cons x xs ih =>
    rw [conjunction, Orbit.valid_bind] at h
    have hx := ih h.1
    have hm := Pair.correct R hd r t f x _ h.2
    rw [Exact] at hx
    rw [Exact, hx] at hm
    rw [conjunction, Query.run_bind, Exact, hm]
    ext g
    rw [Set.mem_inter_iff]
    simp only [all, Set.mem_ofPred_eq, List.forall_mem_cons]

theorem conjunction_compact (l : List (Answer G)) :
    Compact s ((conjunction R r t hd l).run f) := by
  cases l with
  | nil => exact shrink_compact R (some (Tables.Input.whole R))
  | cons x xs =>
    rw [conjunction, Query.run_bind]
    exact Pair.compact _ _ _ _ _ _ _

theorem conjunction_within (l : List (Answer G)) (hc : ∀ z ∈ l, Compact s z) :
    Query.Within (fun q => q.val.measure R) f (conjunction R r t hd l)
      ⟨(l.length + 1) * t.measure R ^ (15 + r.operation), l.length, t.measure R ^ 13⟩ := by
  induction l with
  | nil =>
    have hn := t.min_measure R
    have h : t.measure R * t.measure R ^ r.operation ≤ t.measure R ^ (15 + r.operation) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    simp only [conjunction, List.length_nil, Nat.zero_add, Nat.one_mul, Query.Within,
      Query.localCost, Nat.add_zero, Query.requests]
    exact ⟨h, le_rfl, fun _ he => False.elim (List.not_mem_nil he)⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hc
    have he := Pair.within R hd r t f hc.1 (conjunction_compact R r t hd f xs)
    rw [conjunction, List.length_cons, Nat.succ_mul]
    exact Charges.bind (k := Pair.meet R hd r t x) (ih hc.2) he

end GI.Tables.Listed
