module

public import GIReduce.Bound.Ordinary.Linked.Turn

@[expose] public section

/-!
# Iterating linked comparisons

The initialization computes generators of the full root stabilizer.
Every later list is the compact output of a table comparison. The
correctness invariant records the entire solution coset at each
radius, including the case in which no candidates remain.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] [DecidableEq G]
    {d m s k n l a : ℕ} (t : Input d m s k n G Q)
    (A : Parts t.S.rows (Fin l)) {j : Internal d} {F : Frame j}
    {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (R : t.Routed A F c r p a)
    (i : Fin k) (b : Fin n → Bool) (u : ℕ)
    (f : ∀ y : F.Request c, y.val.Reply)

def walk : ℕ → Query (fun y : F.Request c => y.val.Reply) (Answer (t.S.isotropy i))
  | 0 => .charge (t.width^(8+r.operation)) (.done (some (t.start i)))
  | v+1 => (walk v).bind (t.turn A T R i b v)

theorem walk_short (hu : u ≠ 0) :
    Tables.Compact m ((t.walk A T R i b u).run f) := by
  cases u with
  | zero => exact (hu rfl).elim
  | succ v =>
    rw [walk,Query.run_bind]
    exact t.turn_short A T R i b v f _

theorem walk_width (z : GeneratorCoset (t.S.isotropy i))
    (h : (t.walk A T R i b u).run f = some z) : z.generators.length ≤ t.width^3 := by
  by_cases hu : u = 0
  · subst u
    rw [walk,Query.run,Query.run,Option.some.injEq] at h
    subst z
    exact t.subgroupGens_length i
  exact t.short_width i z (t.walk_short A T R i b u f hu) h

theorem walk_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (t.walk A T R i b u).requests f, y.val.Good (f y)) :
    values ((t.walk A T R i b u).run f) = A.rooted t.S i u t.source b := by
  induction u with
  | zero => exact t.start_exact A i b
  | succ v ih =>
    rw [walk,Query.requests_bind] at hf
    rw [walk,Query.run_bind]
    exact t.turn_exact A T R i b v f ht hp _ (t.walk_width A T R i b v f)
      (ih (fun _ h => hf _ (List.mem_append_left _ h)))
      (fun _ h => hf _ (List.mem_append_right _ h))

end GI.Faithful.Linked.Input
