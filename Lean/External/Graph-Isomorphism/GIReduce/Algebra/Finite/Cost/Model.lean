module

public import GIReduce.Algebra.Finite.Cost.Report
public import GIReduce.Algebra.Finite.Transport.Recursion

@[expose] public section

/-!
# Accounting for the control flow common to the two transporters

The split interface receives one report per available child. It records
only those calls made on the actual path through the split, including
the possible affine join in subspace transport. A coset branch takes
one report per member of the same transversal used by the solver.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

open GI.Position.Batches

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]

structure Tariff (p : ℕ) [Fact p.Prime] (P : Type w) [Fintype P] (rate : ℕ) where
  search : ∀ N : Frame.{u,v} p P, 0 < N.dimension → Fee rate
  simple : ∀ N : Frame.{u,v} p P, 0 < N.dimension → N.Abelian → Fee rate
  narrow : ∀ N : Frame.{u,v} p P, ∀ k, N.Family k → Fee rate
  zero : ∀ N : Frame.{u,v} p P, N.dimension = 0 → Fee rate

variable {D extra rate H : ℕ}

structure Model (E : Engine.{u,v} p P D extra) (rate H : ℕ) where
  zero : ∀ N x h, (E.zero N x h).work = 1
  scalar : ∀ N x h, (E.scalar N x h).work = 1
  split : ∀ N x (hd : N.dimension ≤ D) (C : N.Cut) a b
    (low : ∀ R : C.lower.Section, ∀ y, Result (E.hits R.frame y) extra a)
    (high : ∀ R : C.upper.Section, ∀ y, Result (E.hits R.frame y) extra b)
    (h : ℕ), H ≤ h →
    (∀ R y, Report rate (low R y).work h) →
    (∀ R y, Report rate (high R y).work h) →
    Report rate (E.split N x hd C a b low high).work h

variable [DecidableEq P] (N : Frame.{u,v} p P)

def branches {a cap h : ℕ} {S : Set N.G} (s : List N.G) (hi : (listGroup s).index ≤ cap)
    (hc : TernaryClosed S)
    (solve : ∀ w : N.G, Result {g : listGroup s | g.val * w ∈ S} extra a)
    (r : ∀ w, Report rate (solve w).work h) :
    Report rate (N.branch s hi hc solve).work h := by
  let ws := transversals N.gens cap N.π N.points N.faithful N.full s
  have hw := transversals_spec N.gens cap N.π N.points N.faithful N.full s N.generated hi
  have hn : ws ≠ [] := by
    obtain ⟨w,hm,_⟩ := hw.2 1
    exact List.ne_nil_of_mem hm
  change Report rate ((ws.map (Result.collect (listGroup s) solve)).map Prod.snd).sum h
  rw [List.map_map]
  exact Report.merge _ r ws hn

end GI.FiniteAlgebra.Dispatch.Cost
