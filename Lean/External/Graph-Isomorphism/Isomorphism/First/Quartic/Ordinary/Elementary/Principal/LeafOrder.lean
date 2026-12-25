module

public import GIReduce.Bound.Ordinary.Elementary.Build

@[expose] public section

/-!
# Point order along an affine decomposition

Both the quotient and the checked residual keep the ambient ordered points.
Even an invalid upper answer cannot introduce a leaf with a different order,
because its continuation never issues a request.
-/

namespace GI.Vector.Affine.Large.Plan

open GI.Faithful.Inflated

variable {d k b s p : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M N : Frame.{0,0} p P d}

def PreservesOrder {x : Job N} (Y : Plan M k s b x) : Prop :=
  ∀ (f : Service M k s) (q : Leaf M k s), q ∈ Y.tree.requests f → q.frame.points = N.points

theorem join_order (x : Job N) (C : N.Cut) (h : N.Bounds s)
    (U : Plan M k s b (x.quotient C)) (L : Next x C M k s b)
    (hu : U.PreservesOrder) (hl : ∀ a ha hv, (L a ha hv).PreservesOrder) :
    (join x C h U L).PreservesOrder := by
  intro f q hq
  rw [join, Query.requests, Query.requests_bind, List.mem_append] at hq
  rcases hq with hq|hq
  · exact hu f q hq
  unfold follow at hq
  split at hq
  · contradiction
  split at hq
  · rw [Query.requests_bind, Query.requests, List.append_nil] at hq
    exact hl _ _ _ f q hq
  · contradiction

theorem build_order [DecidableEq P] (A : AffineSolver d k) (ha : A.Priced b)
    {N : Frame.{0,0} p P d} (x : Job N) (h : N.Bounds s) (u : M.Source N) :
    (Large.build A ha x h u).PreservesOrder := by
  rw [Large.build]
  by_cases hs : N.bits ≤ (d+2+Nat.clog 2 s)^k
  · rw [dite_eq_left hs]
    intro f q hq
    contradiction
  rw [dite_eq_right hs]
  dsimp only
  have hw := lt_of_not_ge hs
  cases N.select (positive hw) with
  | inr hi =>
    intro f q hq
    simp only [submit, Query.requests, List.mem_singleton] at hq
    subst q
    rfl
  | inl C =>
    apply join_order
    · exact build_order A ha (x.quotient C) (h.upper C) (u.upper C)
    · intro a hl hv
      exact build_order A ha (x.checkedResidual C a hv) (h.lower C a.generators hl)
        (u.lower C a.generators)
termination_by N.dimension
decreasing_by
  · exact C.upper_lt
  · exact C.lower_lt

end GI.Vector.Affine.Large.Plan
