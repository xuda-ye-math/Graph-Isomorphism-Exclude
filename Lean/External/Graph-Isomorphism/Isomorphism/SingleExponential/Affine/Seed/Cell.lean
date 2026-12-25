module

public import Isomorphism.SingleExponential.Affine.Seed.Access
public import Isomorphism.SingleExponential.Affine.Seed.Compact
public import Isomorphism.Quartic.Affine.Seed.Chart

@[expose] public section

/-!
# The two local solvers on exactly the same chart

On either branch, the same factor action is supplied to the
induced permutation problem. The order test selects the local
method before the matrix of all source and target labels is read.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic
open GI.SingleExponential

abbrev Solver := GI.RAM.Auxiliary.SingleExponential.Solver
abbrev Physical := GI.RAM.Auxiliary.SingleExponential.Physical

section

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : Job M} (w : x.Seed) {b : ℕ}
    (aut : GI.Simple.ExceptionalAut.{0} d b)
    (hs : M.action.Simple) (ho : ¬ Principal M.action x.f)

abbrev localService (aux : Solver) :=
  w.singleExponentialService (Origin w) aux aut hs ho

theorem chart_eq (aux : Solver) :
    (localService w aut hs ho aux).chart = (service w aut hs ho).chart :=
  (Job.Seed.directService_chart w (Origin w) aut hs ho).symm

theorem regularCell (aux : Solver) (j k : w.Row)
    (h : w.order (Origin w) ≤ Job.Seed.cap d b) :
    (localService w aut hs ho aux).grid.cell j k =
      ((localService w aut hs ho aux).chart.bounded aut hs ho h (source w j) (target w k)).answer := by
  rw [Job.Seed.Service.grid_eq,Job.Seed.Service.atPair]
  simp only [localService,Job.Seed.singleExponentialService,dite_eq_left h]

theorem naturalCell (aux : Solver) (j k : w.Row)
    (h : ¬w.order (Origin w) ≤ Job.Seed.cap d b) :
    (localService w aut hs ho aux).grid.cell j k =
      ((localService w aut hs ho aux).chart.viaImage aux (source w j) (target w k)).answer := by
  rw [Job.Seed.Service.grid_eq,Job.Seed.Service.atPair]
  simp only [localService,Job.Seed.singleExponentialService,dite_eq_right h]

end

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x) {b : ℕ}
    (aut : ∀ a, GI.Simple.ExceptionalAut.{0} (d a) b)
    (hs : ∀ a, (M a).action.Simple) (ho : ∀ a, ¬ Principal (M a).action (x a).f)
    (aux : Solver)
    (hc : Presented Γ u x w (fun a => (localService (w a) (aut a) (hs a) (ho a) aux).chart))

def Branch (w : ∀ a, (x a).Seed) (b' : ℕ) : Prop :=
  (∀ a, (w a).order (Origin (w a)) ≤ Job.Seed.cap (d a) b') ∨
  (∀ a, ¬(w a).order (Origin (w a)) ≤ Job.Seed.cap (d a) b')

include h hx hc

theorem singleExponentialCell (ha : Physical aux)
    (hw : Num Γ (fun a => workScale (d a)))
    (hb : Num Γ (fun a => Job.Seed.cap (d a) b))
    (test : Branch w b)
    (j k : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val))
    (hk : Num Γ (fun a => (k a).val)) :
    Word Γ (fun a => Meet.tag
      ((localService (w a) (aut a) (hs a) (ho a) aux).grid.cell (j a) (k a))) := by
  let C := fun a => (localService (w a) (aut a) (hs a) (ho a) aux).chart
  rcases test with t | t
  · apply (Nonprincipal.Direct.bounded h (fun a => Origin (w a)) C
      (fun a => source (w a) (j a)) (fun a => target (w a) (k a)) hs ho aut t hb hc.1
      h.localGens (h.localImages hc.2) (h.sourceTest hx j hj) (h.targetTest hx j k hj hk)).congr
    intro a
    exact congrArg Meet.tag (regularCell (w a) (aut a) (hs a) (ho a) aux (j a) (k a) (t a)).symm
  have hd : ∀ a, (C a).n ≤ d a := fun a =>
    (w a).large_chart (Origin (w a)) (aut a) (hs a) (ho a) (t a)
  apply (h.viaImage hx hc hw hd aux ha j k hj hk).congr
  intro a
  exact congrArg Meet.tag (naturalCell (w a) (aut a) (hs a) (ho a) aux (j a) (k a) (t a)).symm

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
