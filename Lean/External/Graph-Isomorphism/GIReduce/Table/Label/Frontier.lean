module

public import GITheory.Table.Label.Frontier
public import GIReduce.Table.Fixed.Gather

@[expose] public section

/-!
# Executing the target-subset recurrence

All tables of replies are produced by finite query traversals. The
computed function for the previous prefix is reused unchanged for every
entry of the next prefix. Each intersection is made on the original
numbered base through the stabilizer embedding.
-/

namespace GI.Tables.Label.Frontier

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d m : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (c : Cells H m)

abbrev Cache (H : Type) (m : ℕ) := Finset (Fin m) → Answer H

def empty (Y : Finset (Fin m)) : Answer H :=
  if Y = ∅ then Orbit.start S.base else none

def trial (z : Cache H m) (x : Fin m) (Y : Finset (Fin m)) (y : Fin m) :
    Cmd R r t (Answer H) :=
  if y ∈ Y then S.impose r t hd [c x y, z (Y \ {y})] else .done none

def entry (z : Cache H m) (x : Fin m) (Y : Finset (Fin m)) : Cmd R r t (Answer H) :=
  S.gather (trial S r t hd c z x Y)

def loop : List (Fin m) → Cmd R r t (Cache H m)
  | [] => .done (empty S)
  | x :: xs => (loop xs).bind fun z =>
    Collect.fill none (entry S r t hd c z x) (masks m)

/-- Reserve a full linear lookup per target and trial, paying also
for subset construction and the initial compressed whole-group answer. -/
def overhead (m s : ℕ) := (m+1)^4 * (2^m)^2 * (s^2+1)

def solve : Cmd R r t (Answer H) :=
  .charge (overhead m s * t.measure R ^ r.operation)
    ((loop S r t hd c (List.finRange m)).bind fun z => .done (z Finset.univ))

variable (ρ : RightAction H (Fin m)) (f : Replies R r t)

def Right (z : Cache H m) (X : Finset (Fin m)) :=
  ∀ Y, Exact (z Y) (Subset.Exact ρ (entries c) X Y)

theorem empty_right : Right c ρ (empty S) ∅ := by
  intro Y
  unfold empty
  split
  · rename_i he
    rw [he, Subset.exact_empty]
    exact Set.eq_univ_of_forall (Orbit.start_exact S.base)
  · rename_i h
    ext g
    exact iff_of_false id (fun hg => h (hg.1.symm.trans (Subset.act_empty ρ g)))

variable {z : Cache H m} {X : Finset (Fin m)} (hz : Right c ρ z X)
    (x : Fin m) (Y : Finset (Fin m))

include hz in
theorem trial_exact (y : Fin m) (h : Valid f (trial S r t hd c z x Y y)) :
    Exact ((trial S r t hd c z x Y y).run f) (branch ρ (entries c) X Y x y) := by
  revert h
  unfold trial branch
  split
  · intro h
    apply Eq.trans (S.impose_exact _ _ _ _ _ h)
    ext g
    simp only [Listed.all, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, entries, Set.mem_inter_iff, show _ = _ from hz _]
  · exact fun _ => rfl

variable (hc : Compatible ρ (entries c))

include hz hc in
theorem entry_exact (hx : x ∉ X) (h : Valid f (entry S r t hd c z x Y)) :
    Exact ((entry S r t hd c z x Y).run f) (Subset.Exact ρ (entries c) (insert x X) Y) := by
  rw [← step _ _ _ _ _ hc hx]
  exact S.gather_exact _ _ _ (closed _ _ _ _ _ hc hx)
    (trial_exact S r t hd c ρ f hz x Y) h

include hc in
theorem loop_right (l : List (Fin m)) (hl : l.Nodup) (h : Valid f (loop S r t hd c l)) :
    Right c ρ ((loop S r t hd c l).run f) l.toFinset := by
  induction l with
  | nil => exact empty_right S c ρ
  | cons x xs ih =>
    rw [loop, valid_bind] at h
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    have htail := ih hl h.1
    intro Y
    rw [loop, Query.run_bind, List.toFinset_cons, Collect.at_index _ _ _ _ (present Y)]
    apply entry_exact S r t hd c ρ f htail x Y hc (by simpa using hx)
    intro q hq
    apply h.2 q
    rw [Collect.requests]
    exact List.mem_flatMap.mpr ⟨Y,present Y,hq⟩

include hc in
theorem solve_exact (h : Valid f (solve S r t hd c)) :
    Exact ((solve S r t hd c).run f) (Matches ρ (entries c)) := by
  rw [Valid, solve, Query.requests] at h
  have h := (valid_done f _ _).mp h
  rw [solve, Query.run, Query.run_bind, Query.run, ← full]
  have he := loop_right S r t hd c ρ f hc _ (List.nodup_finRange _) h Finset.univ
  rwa [show (List.finRange m).toFinset = Finset.univ by ext; simp] at he

end GI.Tables.Label.Frontier
