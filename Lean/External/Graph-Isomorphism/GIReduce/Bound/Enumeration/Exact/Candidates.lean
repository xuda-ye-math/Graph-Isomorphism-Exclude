module

public import GIReduce.Bound.Enumeration.Exact.Priced
public import GIReduce.Bound.Quartic.Exact.Intersection

@[expose] public section

/-!
# Actual candidate sizes from the two compact presentations

The channel stores a proof at the old, looser threshold. For a request
on the trace we can recover its originating exact frame. The two frame
certificates give the smaller bounds before any weakening for the wire.
-/

namespace GI.Enumeration.Exact

open GI.Bound GI.Faithful
open GI.Faithful.Ordinary (Rules first_size first_order)
open GI.Quartic (First Second Request ProposedReply resolve)
open GI.Quartic.Exact (parameters perform wholeTop perform_requests whole_requests)

variable {d : ℕ} {c : Rules} (hd : 5 ≤ d)
    (A : Ordinary.Exact.Solver c d) (e : ℕ) (layers : Monomial)

theorem first_estimate {x : Faithful.Input d} (t : Terminal x cutMonomial)
    (hs : 1 ≤ x.degree) (f : ∀ j : First (parameters c e layers) x, j.val.Reply)
    (j : First (parameters c e layers) x)
    (hj : j ∈ (perform hd A e layers t hs).requests f) :
    (parameters c e layers).domains.First (Scales.mk d) x.degree j.val.measure j.val.logOrder := by
  rw [perform_requests] at hj
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hj
  exact ⟨first_size t z.property e, first_order t z.property hs⟩

section

variable {p : Parameters} (S : Projection d p.index) (j : Internal d) (r : Request p j)
    (f : ∀ y, ProposedReply p j y)

theorem successful_degree (y : Second p j) (hy : y ∈ (resolve hd S j r).requests f) :
    y.val.degree = r.val.squareDegree := by
  unfold resolve at hy
  rw [Query.requests] at hy
  unfold GI.Quartic.diagonal at hy
  split at hy
  · exact False.elim (List.not_mem_nil hy)
  · obtain rfl := List.mem_singleton.mp hy
    rfl

theorem reduction_estimate (T : Quartic.TrivialTop p d)
    (ha : ∀ g, ∀ z ∈ (T.expand j).requests g,
      p.domains.Second (Scales.mk d) j.measure j.logOrder z.val.squareDegree)
    (y : Second p j) (hy : y ∈ (T.reduction hd S j).requests f) :
    p.domains.Second (Scales.mk d) j.measure j.logOrder y.val.degree := by
  rw [Quartic.TrivialTop.reduction, Query.requests_substitute] at hy
  obtain ⟨r, hr, hy⟩ := List.mem_flatMap.mp hy
  rw [successful_degree hd S j r f y hy]
  exact ha _ _ hr

end

theorem whole_estimate (j : Internal d)
    (f : ∀ z : Request (parameters c e layers) j, z.val.Reply)
    (r : Request (parameters c e layers) j)
    (hr : r ∈ ((wholeTop hd A e layers).expand j).requests f) :
    (parameters c e layers).domains.Second (Scales.mk d) j.measure j.logOrder r.val.squareDegree := by
  rw [whole_requests] at hr
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hr
  exact (c.parameters e).domain_bound j (Ordinary.asSecond e j z)

theorem second_estimate (S : Projection d c.index) (j : Internal d)
    (f : ∀ y, ProposedReply (parameters c e layers) j y)
    (y : Second (parameters c e layers) j)
    (hy : y ∈ ((wholeTop hd A e layers).reduction hd S j).requests f) :
    (parameters c e layers).domains.Second (Scales.mk d) j.measure j.logOrder y.val.degree :=
  reduction_estimate (p := parameters c e layers) hd S j f (wholeTop hd A e layers)
    (whole_estimate hd A e layers j) y hy

end GI.Enumeration.Exact
