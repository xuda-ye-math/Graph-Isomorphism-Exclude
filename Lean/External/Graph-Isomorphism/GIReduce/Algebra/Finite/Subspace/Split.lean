module

public import GIReduce.Algebra.Finite.Subspace.Residual

@[expose] public section

/-!
# Joining a subspace split

First solve inside the cut. Restrict the quotient call to the resulting
coset. If both calls succeed, solve the residual affine problem once on
the simultaneous stabilizer and return to the original group.
-/

namespace GI.FiniteAlgebra.Dispatch.Rows

open Transport

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] {N : Frame.{u,v} p P}
    (x : Rows N) (C : N.Cut)

def extraCost (D : ℕ) := (D^2 + 1)^30

def second {a b : ℕ}
    (high : ∀ R : C.upper.Section, ∀ y : Rows R.frame, Result y.solutions a b)
    (z : GeneratorCoset N.G) (hz : z.solutions = (x.interior C).solutions) :
    Result (x.endpoints C) a b := by
  let v := x.exterior C
  let u := high (.inside z.generators) (v.restrict z.generators z.rep)
  let e := Result.embed z.rep (u.replace (v.restrict_exact z.generators z.rep))
  apply e.replace
  change v.solutions ∩ z.solutions = (x.interior C).solutions ∩ v.solutions
  rw [hz]
  exact Set.inter_comm _ _

variable [DecidableEq P] (σ : Selector.{u,v} p P) {D : ℕ} (hD : N.dimension ≤ D)

def join (z : GeneratorCoset N.G) (hz : z.solutions = x.endpoints C) :
    Result x.solutions 0 (extraCost D) := by
  let y := x.restrict z.generators z.rep
  let B := C.restrict z.generators
  have h := x.locked C z hz
  let a := y.residual B h
  let u := a.solve σ
  let e := Result.embed z.rep ((u.replace (y.residual_exact B h)).replace
    (x.restrict_exact z.generators z.rep))
  have hi : x.solutions ⊆ z.solutions := (x.projects C).trans hz.symm.le
  refine (e.replace (Set.inter_eq_left.mpr hi)).relax ?_
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  exact (y.dimension B h).trans (Nat.pow_le_pow_left hD 2)

def split (a b : ℕ)
    (low : ∀ R : C.lower.Section, ∀ y : Rows R.frame, Result y.solutions (extraCost D) a)
    (high : ∀ R : C.upper.Section, ∀ y : Rows R.frame, Result y.solutions (extraCost D) b) :
    Result x.solutions (extraCost D) (a+b) := by
  let r := low .all (x.interior C)
  cases hr : r.answer with
  | none => exact r.firstFailure hr (fun _ h => (x.projects C h).1) b
  | some z =>
    have hz : z.solutions = (x.interior C).solutions := by
      have he := r.correct
      rw [hr] at he
      exact he
    let e := x.second C high z hz
    cases he : e.answer with
    | none =>
      have ht := e.correct
      rw [he] at ht
      exact r.combine e none
        (Set.eq_empty_of_subset_empty ((x.projects C).trans ht.symm.le)).symm 0 (Nat.zero_le _)
    | some v =>
      have hv : v.solutions = x.endpoints C := by
        have ht := e.correct
        rw [he] at ht
        exact ht
      let t := x.join C σ hD v hv
      exact r.combine e t.answer t.correct t.work (by simpa using t.bound)

end GI.FiniteAlgebra.Dispatch.Rows
