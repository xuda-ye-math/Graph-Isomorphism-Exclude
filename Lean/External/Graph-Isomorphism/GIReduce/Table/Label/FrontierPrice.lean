module

public import GIReduce.Table.Label.Frontier

@[expose] public section

/-!
# Cost of the cached subset solver

An entry tries m targets with at most three single-block intersections
per target. At each of m stages exactly 2^m entries are filled. All
answers are recompressed, including after arbitrary oracle replies.
-/

namespace GI.Tables.Label.Frontier

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d m : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (c : Cells H m) (f : Replies R r t)

def entryWork (N e m s : ℕ) :=
  m * (s ^ 2 + 1) * N ^ e + m * (4 * (s ^ 2 + 1) * N ^ e + 4 * N ^ (15 + e))

def limits (N e m s : ℕ) : Query.Limits :=
  ⟨overhead m s * N ^ e + m * (2 ^ m * entryWork N e m s),
    m * (2 ^ m * (m * 3)), N ^ 13⟩

theorem loop_small (l : List (Fin m)) (Y : Finset (Fin m)) :
    Compact s ((loop S r t hd c l).run f Y) := by
  cases l with
  | nil =>
    rw [loop,Query.run,empty]
    split
    · exact shrink_compact S.base _
    · exact fun _ h => by contradiction
  | cons x xs =>
    rw [loop,Query.run_bind,Collect.at_index _ _ _ _ (present Y)]
    exact S.gather_compact _ _

theorem solve_small : Compact s ((solve S r t hd c).run f) := by
  rw [solve,Query.run,Query.run_bind,Query.run]
  exact loop_small _ _ _ _ _ _ _ _

variable (hc : SmallCells s c)

include hc

theorem entry_within (z : Cache H m) (hz : ∀ Y, Compact s (z Y)) (x : Fin m)
    (Y : Finset (Fin m)) :
    Query.Within (fun q => q.val.measure R) f (entry S r t hd c z x Y)
      ⟨entryWork (t.measure R) r.operation m s, m * 3, t.measure R ^ 13⟩ := by
  let N := t.measure R
  let e := r.operation
  apply S.gather_within (b := ⟨4 * (s ^ 2 + 1) * N ^ e + 4 * N ^ (15 + e), 3, N ^ 13⟩)
  intro y
  unfold trial
  split
  · apply S.impose_within
    simp only [List.forall_mem_cons]
    exact ⟨hc _ _, hz _, fun _ h => False.elim (List.not_mem_nil h)⟩
  · exact Charges.done _

theorem loop_within (l : List (Fin m)) :
    Query.Within (fun q => q.val.measure R) f (loop S r t hd c l)
      ⟨l.length * (2 ^ m * entryWork (t.measure R) r.operation m s),
        l.length * (2 ^ m * (m * 3)), t.measure R ^ 13⟩ := by
  induction l with
  | nil => exact Charges.done _
  | cons x xs ih =>
    rw [loop, List.length_cons, Nat.succ_mul, Nat.succ_mul xs.length]
    apply Charges.bind ih
    have h := Collect.within none _ f (masks m) (size := fun q => q.val.measure R)
      (b := ⟨entryWork (t.measure R) r.operation m s, m * 3, t.measure R ^ 13⟩)
      (fun Y _ => entry_within S r t hd c f hc _ (loop_small S r t hd c f xs) x Y)
    rwa [count] at h

theorem solve_within :
    Query.Within (fun q => q.val.measure R) f (solve S r t hd c)
      (limits (t.measure R) r.operation m s) := by
  have he := loop_within S r t hd c f hc (List.finRange m)
  rw [List.length_finRange] at he
  apply Charges.charge
  rw [Query.Within, Query.localCost_bind, Query.localCost, Nat.add_zero,
    Query.requests_bind, Query.requests, List.append_nil]
  exact he

end GI.Tables.Label.Frontier
