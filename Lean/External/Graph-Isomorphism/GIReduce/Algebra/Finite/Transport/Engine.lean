module

public import GIReduce.Algebra.Finite.Transport.Branches
public import GIReduce.Algebra.Finite.Transport.Choice

@[expose] public section

/-!
# Shared control flow for affine and subspace transport

The two problems differ in the order of a split, the residual constraints
and the scalar base case. Both descend to the same two smaller modules,
possibly after a restriction to the stabilizer found by the first call.
An auxiliary affine call in a subspace join is accounted for by `extra`.
-/

namespace GI.FiniteAlgebra.Dispatch

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]

namespace Frame

variable {N : Frame.{u,v} p P}

inductive Section (N : Frame.{u,v} p P)
  | all
  | inside (s : List N.G)

namespace Section

def frame : N.Section → Frame.{u,v} p P
  | .all => N
  | .inside s => N.restrict s

@[simp] theorem dimension (R : N.Section) : R.frame.dimension = N.dimension := by
  cases R <;> rfl

theorem abelian (R : N.Section) (ha : N.Abelian) : R.frame.Abelian := by
  cases R with
  | all => exact ha
  | inside s =>
    exact N.restrict_abelian (fun g _ h _ => ha g (Subgroup.mem_top _) h (Subgroup.mem_top _))

def preserve {k : ℕ} (R : N.Section) (B : N.Family k) : R.frame.Family k :=
  match R with
  | .all => B
  | .inside s => B.restrict s

end Section
end Frame

structure Engine (p : ℕ) [Fact p.Prime] (P : Type w) [Fintype P] (D extra : ℕ) where
  Job : Frame.{u,v} p P → Type (max u v)
  hits : ∀ (N : Frame.{u,v} p P), Job N → Set N.G
  closed : ∀ N x, TernaryClosed (hits N x)
  branch : ∀ N, Job N → ∀ s : List N.G, N.G → Job (N.restrict s)
  branch_exact : ∀ N x s w, hits (N.restrict s) (branch N x s w) =
    {g : listGroup s | g.val * w ∈ hits N x}
  zero : ∀ N x, N.dimension = 0 → Result (hits N x) extra 1
  scalar : ∀ N x, N.action.Scalar → Result (hits N x) extra 1
  split : ∀ N x, N.dimension ≤ D → ∀ (C : N.Cut) (a b : ℕ),
    (∀ R : C.lower.Section, ∀ y, Result (hits R.frame y) extra a) →
    (∀ R : C.upper.Section, ∀ y, Result (hits R.frame y) extra b) →
    Result (hits N x) extra (a+b)

namespace Engine

variable {D extra : ℕ} [DecidableEq P] (E : Engine.{u,v} p P D extra)
    (σ : Selector.{u,v} p P)

def shorten (N : Frame.{u,v} p P) {x : E.Job N} {a : ℕ}
    (r : Result (E.hits N x) extra a) : Result (E.hits N x) extra a :=
  r.shorten N.π N.points N.faithful N.full

def abelian (N : Frame.{u,v} p P) (x : E.Job N) (hn : 0 < N.dimension)
    (hD : N.dimension ≤ D) (ha : N.Abelian) : Result (E.hits N x) extra N.dimension :=
  E.shorten N <| match σ.abelian N hn ha with
  | .base h => (E.scalar N x h).relax hn
  | .cut C =>
    (E.split N x hD C C.lower.dimension C.upper.dimension
      (fun R y => (abelian R.frame y (R.dimension.symm ▸ C.lower_pos)
        (R.dimension.symm ▸ C.lower_lt.le.trans hD)
        (R.abelian (C.lower_abelian ha))).relax R.dimension.le)
      (fun R y => (abelian R.frame y (R.dimension.symm ▸ C.upper_pos)
        (R.dimension.symm ▸ C.upper_lt.le.trans hD)
        (R.abelian (C.upper_abelian ha))).relax R.dimension.le)).relax C.sum_eq.le
termination_by N.dimension
decreasing_by
  · exact R.dimension.trans_lt C.lower_lt
  · exact R.dimension.trans_lt C.upper_lt

end Engine
end GI.FiniteAlgebra.Dispatch
