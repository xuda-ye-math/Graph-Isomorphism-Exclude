module

public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Fresh
public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Handle

@[expose] public section

/-!
# Fewer-letter batches at a part

The continuation of the batch returns a non-full restriction of the
comparison of the part. The common tail of the enclosing frame is restored
after the replies are combined.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Adaptive First.Quartic.Inflation Affine.Mixed GI.Position.BudgetTest
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

/-- The requests of a fewer-letter batch, without their continuation. -/
structure FreshRequests (w : Site) (c : ℕ) where
  positive : 0 < w.j.degree
  n : ℕ
  count : n ≤ 2 ^ (c * w.j.degree)
  job : Fin n → Double.Job
  smaller : ∀ j, 4 * (job j).degree ≤ 3 * w.j.degree
  small : ∀ j, (job j).dimension ≤ 2 ^ (c * w.j.degree) * w.j.dimension
  compact : ∀ j, (job j).env ≤ w.j.env

namespace FreshRequests

variable {c : ℕ} {w : Site} (a : Part w) (s : FreshRequests w c)

abbrev Replies := ∀ j, (s.job j).q.Reply

variable (finish : s.Replies → Nonfull a.q.goal)

/-- The batch with the continuation restored to the enclosing frame. -/
def fresh : w.Fresh c where
  positive := s.positive
  n := s.n
  count := s.count
  job := s.job
  smaller := s.smaller
  small := s.small
  compact := s.compact
  back r := returnTo w.x ((finish r).weaken a.keeps)

def task : w.Task c := (s.fresh a finish).task

variable {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {f : entries.Steps c} (a : ∀ i, Part (w i)) (s : ∀ i, FreshRequests (w i) c)
    (finish : ∀ i, (s i).Replies → Nonfull (a i).q.goal)
    (v : Site.Input f Γ w d)
    (h : Site.Fresh.Inputs Γ (fun i => (s i).fresh (a i) (finish i)))

include v h in
/-- The physical replay of a fewer-letter batch at a part. -/
theorem handles
    (back : ∀ {β : Type} (e : β → α) (r : ∀ i, (s (e i)).Replies),
      Site.Fresh.Returned (Γ.reindex e)
        (fun i => (s (e i)).fresh (a (e i)) (finish (e i))) r →
      Word (Γ.reindex e) (fun i => Solvable.reply (a (e i)).q.u (finish (e i) (r i)).answer)) :
    Site.Handles f Γ w (fun i => (s i).task (a i) (finish i)) := by
  apply Site.Fresh.handles h
  intro β e r log
  have res := back e r log
  have z := Return.restore (p := fun i => (w (e i)).j.charged) (fun i => (w (e i)).x)
    (fun i => (finish (e i) (r i)).weaken (a (e i)).keeps)
    (v.frame.degree.reindex e) (v.frame.coset.reindex e) res
  exact z.congr fun i => ((Relay.verdict_eq (w (e i)).parent
    (returnTo (w (e i)).x ((finish (e i) (r i)).weaken (a (e i)).keeps))).symm).trans
      (entries.ordinary_verdict _ _)

end FreshRequests

end GI.RAM.Auxiliary.SingleExponential.Components
