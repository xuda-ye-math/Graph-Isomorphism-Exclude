module

public import GIReduce.Algebra.Finite.Cost.Affine
public import GIReduce.Algebra.Finite.Subspace.Transport

@[expose] public section

/-!
# The subspace call tree

The lower answer selects a quotient job, if any. Only a successful
second call produces an affine residual. Its own recursion is included
in the totals with height allowance set by the initial dimension.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {rate D h : ℕ} (t : Tariff.{u,v} p P rate) (σ : Selector.{u,v} p P)
    {N : Frame.{u,v} p P} (x : Rows N) (C : N.Cut)

def residual (hd : N.dimension ≤ D) (v : GeneratorCoset N.G)
    (hv : v.solutions = x.endpoints C) (hh : 4*D^2+2 ≤ h) :
    Report rate (x.join C σ hd v hv).work h := by
  let y := x.restrict v.generators v.rep
  let B := C.restrict v.generators
  have he := x.locked C v hv
  have hw : (y.space B he).dimension ≤ D^2 :=
    (y.dimension B he).trans (Nat.pow_le_pow_left hd 2)
  exact (affine t σ (y.residual B he)).relax (by omega)

def split (hd : N.dimension ≤ D) (a b : ℕ)
    (low : ∀ R : C.lower.Section, ∀ y : Rows R.frame, Result y.solutions (Rows.extraCost D) a)
    (high : ∀ R : C.upper.Section, ∀ y : Rows R.frame, Result y.solutions (Rows.extraCost D) b)
    (h : ℕ) (hh : 4*D^2+2 ≤ h)
    (l : ∀ R y, Report rate (low R y).work h)
    (u : ∀ R y, Report rate (high R y).work h) :
    Report rate (x.split C σ hd a b low high).work h := by
  let r := low .all (x.interior C)
  let L := l .all (x.interior C)
  unfold Rows.split
  cases hr : r.answer with
  | none =>
    erw [cases_none hr,along hr]
    exact L
  | some z =>
    rw [cases_some hr]
    erw [along hr]
    have hz : z.solutions = (x.interior C).solutions := by
      have ht := r.correct
      rw [hr] at ht
      exact ht
    let e := x.second C high z hz
    let y := (x.exterior C).restrict z.generators z.rep
    have T : Report rate e.work h := u (.inside z.generators) y
    cases he : e.answer with
    | none =>
      erw [cases_none he,along he]
      exact L.join T
    | some v =>
      erw [cases_some he,along he]
      have hv : v.solutions = x.endpoints C := by
        have ht := e.correct
        rw [he] at ht
        exact ht
      exact (L.join T).join (residual t σ x C hd v hv hh)

def subspaceModel (D : ℕ) :
    Model (Rows.engine p P σ D) rate (4*D^2+2) where
  zero _ _ _ := rfl
  scalar _ _ _ := rfl
  split _ x hd C := split t σ x C hd

def rows : Report rate (x.solve σ).work (4*N.dimension+(4*N.dimension^2+2)+2) :=
  (subspaceModel t σ N.dimension).solve t σ N x le_rfl

end GI.FiniteAlgebra.Dispatch.Cost
