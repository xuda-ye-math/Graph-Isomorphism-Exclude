module

public import GIReduce.Algebra.Finite.Cost.Bounds.Join

@[expose] public section

/-!
# The subspace schedule, including both early failures

Each successful endpoint answer supplies the subgroup generators of
the next job. A failed endpoint skips the residual completely. Every
successful join pays for the projection calculations and the entire
affine recursion, even if the latter finds no valid transport.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P} {c : Capacity P} {D : ℕ} (x : Rows N) (C : N.Cut)

def splitLedger (F : Rates.{u,v} p c) (hd : N.dimension ≤ D) (a b : ℕ)
    (low : ∀ R : C.lower.Section, ∀ y : Rows R.frame, Result y.solutions (Rows.extraCost D) a)
    (high : ∀ R : C.upper.Section, ∀ y : Rows R.frame, Result y.solutions (Rows.extraCost D) b)
    (h : ℕ) (hh : 4*D^2+2 ≤ h) (e : Fits c N (h+1)) (ax : SmallRows c x)
    (hc : C.rows.length ≤ N.width) (fee : Fee F.phase)
    (l : ∀ R y, Fits c R.frame h → SmallRows c y → Ticket F (low R y) h)
    (u : ∀ R y, Fits c R.frame h → SmallRows c y → Ticket F (high R y) h) :
    Report F.total (x.split C (effective p P) hd a b low high).work (h+1) := by
  let r := low .all (x.interior C)
  let L := l .all (x.interior C) ((e.lower C hc).weaken (Nat.le_succ _)) (ax.interior C hc)
  let f := interiorFee e ax C hc
  unfold Rows.split
  cases hr : r.answer with
  | none =>
    erw [cases_none hr,along hr]
    exact L.report.visit (plus fee (F.cut e f (free _) false none (by intro _ he; contradiction)))
  | some z =>
    erw [cases_some hr,along hr]
    have hz : z.solutions = (x.interior C).solutions := by
      have ht := r.correct
      rw [hr] at ht
      exact ht
    let q := x.second C high z hz
    let y := (x.exterior C).restrict z.generators z.rep
    let U := u (.inside z.generators) y
      (((e.upper C).restrict z.generators (L.short z hr)).weaken (Nat.le_succ _))
      ((ax.exterior C).restrict _ _)
    let T : Report F.total q.work h := U.report
    cases he : q.answer with
    | none =>
      erw [cases_none he,along he]
      exact (L.report.join T).visit (plus fee (F.cut e f (free _) false none (by intro _ he; contradiction)))
    | some v =>
      erw [cases_some he,along he]
      have hv : v.solutions = x.endpoints C := by
        have ht := q.correct
        rw [he] at ht
        exact ht
      have hs := second_short x C high z hz U.short v he
      let R := residualLedger x C F hd v hv hh e ax hs
      let B := C.restrict v.generators
      let g := joinFee (e.restrict v.generators hs) (ax.restrict _ v.rep) B hc
      exact ((L.report.join T).join R).visit (plus fee (F.cut e f g true _ (residual_short x C hd v hv hs)))

def subspacePolicy (F : Rates.{u,v} p c) (D : ℕ) :
    Schedule (Rows.engine.{u,v} p P (effective p P) D) F (4*D^2+2) where
  valid _ x := SmallRows c x
  shift _ _ s w a := a.restrict s w
  zero _ _ _ := rfl
  scalar _ _ _ := rfl
  fees _ x hs a _ e := F.subspace e x a hs
  split _ x hd C := splitLedger x C F hd

def rowBy (F : Rates.{u,v} p c) (e : Fits c N (height N.dimension)) (a : SmallRows c x) :
    Report F.total (x.solve (effective p P)).work (height N.dimension) :=
  (subspacePolicy F N.dimension).solve N x le_rfl e a

def rowLedger (e : Fits c N (height N.dimension)) (a : SmallRows c x) :
    Report (localLimit p c) (x.solve (effective p P)).work (height N.dimension) :=
  rowBy x (Rates.rows p c) e a

theorem rowLedger_bound (e : Fits c N (height N.dimension)) (a : SmallRows c x) :
    (rowLedger x e a).charge ≤ leaves N.dimension * height N.dimension * localLimit p c :=
  (rowLedger x e a).charge_bound.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (x.solve_work _)))

end GI.FiniteAlgebra.Dispatch.Cost
