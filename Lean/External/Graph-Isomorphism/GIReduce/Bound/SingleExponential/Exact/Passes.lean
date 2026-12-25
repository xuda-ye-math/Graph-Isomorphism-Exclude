module

public import GIReduce.Bound.SingleExponential.Exact.Priced
public import GIReduce.Bound.SingleExponential.Filter
public import GIReduce.Bound.Enumeration.Exact.Passes

@[expose] public section

/-!
# Actual prices of the two exact-frame passes

Both passes preserve the request order and the proofs of every
candidate's domain. A bound on the two dialogues separately
pays for the continuation at each occurrence of a request.
-/

namespace GI.SingleExponential

open GI.Bound GI.Faithful
open GI.Quartic (First Second Proposal Replies ProposedReply relabel)
open GI.Enumeration (Passes)
open GI.Quartic.Exact (parameters perform wholeTop Choose)

namespace Passes

variable {p : Parameters} {d : ℕ} (T : Passes p d) (hd : 5 ≤ d)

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

theorem priced (h : Priced T) : Expansion.Priced (T.expansion hd) := by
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

open GI.Enumeration.Exact (passes first_estimate second_estimate)

theorem priced (ha : Priced A) (hs : S.Correct) (hp : ProjectionPriced S layers) :
    Passes.Priced (passes hd pick A e layers S) where
  cut x h f := perform_priced hd A e layers (pick x h) h.le f ha
  whole j f := second_priced hd A e layers ha S hs hp j f
  first_size x h f := first_estimate hd A e layers (pick x h) h.le f
  second_size j f := second_estimate hd A e layers S j f

end Exact

end GI.SingleExponential
