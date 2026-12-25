module

public import GIReduce.Bound.Enumeration.Exact.Candidates
public import GIReduce.Bound.Enumeration.Filter

@[expose] public section

/-!
# Composition of the two exact-frame passes

The intermediate presentation is charged at its own measure. The second
pass runs once for each occurrence in the adaptive first trace. The square
action enters only the direct solver, after its faithful domain has been
bounded using the disjoint-union degree.
-/

namespace GI.Enumeration

open GI.Bound GI.Faithful
open GI.Quartic (First Second Proposal Replies ProposedReply relabel)
open GI.Quartic.Exact (parameters perform wholeTop Choose)

structure Passes (p : Parameters) (d : ℕ) where
  cut (x : Faithful.Input d) : 1 < x.degree → Query (fun j : First p x => j.val.Reply) x.Reply
  whole (j : Internal d) : Query (ProposedReply p j) j.Reply

namespace Passes

variable {p : Parameters} {d : ℕ} (T : Passes p d) (hd : 5 ≤ d)

def second (x : Faithful.Input d) (j : First p x) :
    Query (fun y : Proposal p x => y.val.Reply) j.val.Reply :=
  Query.reindex (Reply := fun y : Proposal p x => y.val.Reply) (relabel hd x j) (T.whole j.val)

def expansion : Expansion p d where
  expand x hs _ := (T.cut x hs).substitute (T.second hd x)

structure Correct : Prop where
  cut (x : Faithful.Input d) (hs : 1 < x.degree) (f : ∀ j : First p x, j.val.Reply) :
    (∀ j ∈ (T.cut x hs).requests f, j.val.Good (f j)) → x.Good ((T.cut x hs).run f)
  whole (j : Internal d) (f : ∀ y, ProposedReply p j y) :
    (∀ y ∈ (T.whole j).requests f, y.val.Good (f y)) → j.Good ((T.whole j).run f)

structure Priced : Prop where
  cut (x : Faithful.Input d) (hs : 1 < x.degree) (f : ∀ j : First p x, j.val.Reply) :
    Query.Within (fun j => j.val.measure) f (T.cut x hs) (limits p.first d (x.degree + 2))
  whole (j : Internal d) (f : ∀ y, ProposedReply p j y) :
    Query.Within (fun y => y.val.measure) f (T.whole j) (limits p.secondPrice d j.measure)
  first_size (x : Faithful.Input d) (hs : 1 < x.degree) (f : ∀ j : First p x, j.val.Reply) :
    ∀ j ∈ (T.cut x hs).requests f,
      p.domains.First (Scales.mk d) x.degree j.val.measure j.val.logOrder
  second_size (j : Internal d) (f : ∀ y, ProposedReply p j y) :
    ∀ y ∈ (T.whole j).requests f,
      p.domains.Second (Scales.mk d) j.measure j.logOrder y.val.degree

theorem requests (x : Faithful.Input d) (hs : 1 < x.degree)
    (hp : requestScale d < x.degree + 2) (f : Replies p x) :
    ((T.expansion hd).expand x hs hp).requests f =
      ((T.cut x hs).requests (Query.induced (T.second hd x) f)).flatMap
        (fun j : First p x => ((T.whole j.val).requests
          (fun y => f (relabel hd x j y))).map (relabel hd x j)) := by
  rw [expansion, Query.requests_substitute]
  simp only [second, Query.reindex_requests]

theorem correct (h : T.Correct) : (T.expansion hd).Correct := by
  intro x hs hp f hf
  rw [expansion, Query.run_substitute]
  apply h.cut
  intro j hj
  rw [Query.induced, second, Query.reindex_run]
  apply h.whole
  intro y hy
  apply hf (relabel hd x j y)
  rw [T.requests]
  exact List.mem_flatMap.mpr ⟨j, hj, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

theorem priced (h : T.Priced) : (T.expansion hd).Priced := by
  intro x hs hp f
  constructor
  · apply within_substitute hd (by omega) (h.cut x hs _)
    intro j _
    exact Query.reindex_within _ _ (h.whole j.val _)
  intro y hy
  rw [T.requests] at hy
  obtain ⟨j, hj, hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact DomainBounds.combine (h.first_size x hs _ j hj) (h.second_size j.val _ z hz)

end Passes

namespace Exact

variable {c : Ordinary.Rules} {d : ℕ} (hd : 5 ≤ d) (pick : Choose d)
    (A : Ordinary.Exact.Solver c d) (e : ℕ) (layers : Monomial) (S : Projection d c.index)

def passes : Passes (parameters c e layers) d where
  cut x hs := perform hd A e layers (pick x hs) hs.le
  whole j := (wholeTop hd A e layers).reduction hd S j

theorem correct (ha : A.Correct) (hs : S.Correct) :
    (passes hd pick A e layers S).Correct where
  cut _ _ f := Quartic.Exact.perform_correct hd A e layers _ _ f ha
  whole j f := (wholeTop hd A e layers).correct hd S j f
    (Quartic.Exact.whole_correct hd A e layers ha) hs

theorem priced (ha : Priced A) (hs : S.Correct) (hp : ProjectionPriced S layers) :
    (passes hd pick A e layers S).Priced where
  cut x h f := perform_priced hd A e layers (pick x h) h.le f ha
  whole j f := second_priced hd A e layers ha S hs hp j f
  first_size x h f := first_estimate hd A e layers (pick x h) h.le f
  second_size j f := second_estimate hd A e layers S j f

end Exact

end GI.Enumeration
