module

public import GIReduce.Bound.LogSquared.Accounting

@[expose] public section

/-!
# Separate the size of an intermediate message from its covering degree

Use the existing two adaptive dialogues and their proof of correctness.
The second count depends on the covering degree. Substitution of the
long message length in that count would lose the polynomial bound.
-/

namespace GI.LogSquared
open GI.Faithful GI.Bound
open GI.Enumeration (Passes)
open GI.Quartic (Replies ProposedReply relabel)

namespace Pass
variable {p : Parameters} {d : ℕ} (T : Passes p d) (hd : 5 ≤ d)

def join : Expansion p d where
  expand x hs _ := (T.cut x hs).substitute (T.second hd x)

theorem requests (x : Faithful.Input d) (hs : 1 < x.degree) (hl : d < x.degree)
    (f : Replies p x) :
    ((join T hd).expand x hs hl).requests f =
      ((T.cut x hs).requests (Query.induced (T.second hd x) f)).flatMap
        (fun j : Quartic.First p x => ((T.whole j.val).requests
          (fun y => f (relabel hd x j y))).map (relabel hd x j)) := by
  rw [join,Query.requests_substitute]
  simp only [Enumeration.Passes.second,Query.reindex_requests]

theorem correct (h : T.Correct) : (join T hd).Correct := by
  intro x hs hl f hf
  rw [join,Query.run_substitute]
  apply h.cut
  intro j hj
  rw [Query.induced,Enumeration.Passes.second,Query.reindex_run]
  apply h.whole
  intro y hy
  apply hf (relabel hd x j y)
  rw [requests]
  exact List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

/-- Three independent bounds for the first trace and two for the second.
The hypothesis on second-stage occurrences concerns only what was asked. -/
structure Priced (a b c e f g k : ℕ) : Prop where
  cut (x : Faithful.Input d) (hs : 1 < x.degree) (hl : d < x.degree)
      (r : ∀ j : Quartic.First p x, j.val.Reply) :
    (T.cut x hs).localCost r ≤ LogSquaredBudget a b x.degree d ∧
    ((T.cut x hs).requests r).length ≤ (x.degree+2)^c ∧
    ∀ j ∈ (T.cut x hs).requests r,
      d+2+j.val.degree ≤ (x.degree+2)^e ∧ j.val.Compact ∧
      First p.domains d x.degree j.val.measure j.val.logOrder
  whole (j : Internal d) (compact : j.Compact) (r : ∀ y, ProposedReply p j y) :
    (T.whole j).localCost r ≤ LogSquaredBudget f g j.measure d ∧
    ((T.whole j).requests r).length ≤ (d+2+j.degree)^k ∧
    ∀ y ∈ (T.whole j).requests r, Second p.domains d j.measure j.logOrder y.val.degree

variable {a b c e f g k : ℕ}

theorem count (price : Priced T a b c e f g k) (x : Faithful.Input d)
    (hs : 1 < x.degree) (hl : d < x.degree) (r : Replies p x) :
    (((join T hd).expand x hs hl).requests r).length ≤ (x.degree+2)^(c+e*k) := by
  rw [requests,pow_add,pow_mul]
  obtain ⟨_,hc,cover⟩ := price.cut x hs hl (Query.induced (T.second hd x) r)
  refine (Query.flatMap_length_le _ _ _ ?_).trans (Nat.mul_le_mul_right _ hc)
  intro j hj
  rw [List.length_map]
  exact (price.whole j.val (cover j hj).2.1 _).2.1.trans (Nat.pow_le_pow_left (cover j hj).1 _)

theorem degree (price : Priced T a b c e f g k) (x : Faithful.Input d)
    (hs : 1 < x.degree) (hl : d < x.degree) (r : Replies p x)
    (y : Quartic.Proposal p x) (hy : y ∈ ((join T hd).expand x hs hl).requests r) :
    Candidate d (exponent p.domains).param (exponent p.domains).size x.degree y.val.degree := by
  rw [requests] at hy
  obtain ⟨j,hj,hmem⟩ := List.mem_flatMap.mp hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hmem
  obtain ⟨_,hc,hf⟩ := (price.cut x hs hl _).2.2 j hj
  exact combine hf ((price.whole j.val hc _).2.2 z hz)

end Pass
end GI.LogSquared
