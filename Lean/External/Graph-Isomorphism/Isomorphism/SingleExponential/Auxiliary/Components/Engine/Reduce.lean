module

public import Isomorphism.SingleExponential.Auxiliary.Components.Engine.Detect
public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Fixed

@[expose] public section

/-!
# The component reduction after the endpoint scan

All exact movement requests use the inherited frame. A common-unit
test returns the strict side immediately on success. Only its negative
branch invokes the synchronization procedure.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {α : Type} {Γ : Context α} {w : α → Site} {c : ℕ} {f : entries.Steps c}
    {d : ∀ i, Displayed (w i).x} {a : ∀ i, Part (w i)}

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

abbrev Synchronize (c : ℕ) :=
  ∀ {w : Site}, Displayed w.x → ∀ (a : Part w), a.Bounds →
    ∀ {r : Hand} (A : a.q.DemandAt r), A.Paid w.j.degree (allowance w) →
    ¬Common.Successful A.rules a.q.gens → Reduction.Result a c

def Synchronize.Renders (k : Synchronize c) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
      {f : entries.Steps c} (a : ∀ i, Part (w i)) (h : ∀ i, (a i).Bounds)
      {r : Hand} (A : ∀ i, (a i).q.DemandAt r)
      (b : ∀ i, (A i).Paid (w i).j.degree (allowance (w i)))
      (s : ∀ i, ¬Common.Successful (A i).rules (a i).q.gens),
    Input f Γ w d → Listed Γ (fun i => (a i).q) r A →
    Reduction.Delivered f Γ w a (fun i => k (d i) (a i) (h i) (A i) (b i) (s i))

variable (k : Synchronize c) (hk : k.Renders) (S : SmallTable.Solver) (hc : 2 ≤ c)

section

variable {w : Site} (d : Displayed w.x) (a : Part w) (h : a.Bounds)

open scoped Classical in
def common {r : Hand} (A : a.q.DemandAt r) (b : A.Paid w.j.degree (allowance w)) :
    Reduction.Result a c :=
  if s : Common.Successful A.rules a.q.gens then a.success A s
  else k d a h A b s

def reduce : PathAnswer a.q w.j.dimension → Reduction.Result a c
  | .cut x => a.stop x
  | .selected _ A b => a.common k d h A b
  | .fixed t => .task (t.task d)
  | .board b p => .task ((b.schedule p hc).task a (b.finish S))

end

variable (v : Input f Γ w d) (h : ∀ i, (a i).Bounds)
include v

include hk in
theorem tested {r : Hand} (A : ∀ i, (a i).q.DemandAt r)
    (b : ∀ i, (A i).Paid (w i).j.degree (allowance (w i)))
    (u : Listed Γ (fun i => (a i).q) r A) :
    Reduction.Delivered f Γ w a
      (fun i => (a i).common k (d i) (h i) (A i) (b i)) := by
  let P := fun i => Common.Successful (A i).rules (a i).q.gens
  apply Reduction.Delivered.branch P u.successful
  · let g := @Subtype.val α P
    apply (succeeded (f := f) (a := fun i => a (g i)) (u.reindex g)
      (fun i => i.property)).congr
    intro i
    rw [common,dite_eq_left i.property]
  · let g := @Subtype.val α fun i => ¬P i
    apply (hk (fun i => a (g i)) (fun i => h (g i)) (fun i => A (g i))
      (fun i => b (g i)) (fun i => i.property) (v.reindex g) (u.reindex g)).congr
    intro i
    rw [common,dite_eq_right i.property]

theorem boarded (a : ∀ i, Part (w i)) (b : ∀ i, Board (a i).q)
    (p : ∀ i, (b i).Price (w i).j.dimension)
    (u : Board.Visible Γ (fun i => (a i).q) b) (t : Presented Γ (fun i => (a i).q)) :
    Site.Handles f Γ w
      (fun i => ((b i).schedule (p i) hc).task (a i) ((b i).finish S)) := by
  apply Schedule.handles a _ _ v (u.inputs p hc)
  intro β g r log
  exact (u.reindex g).finish (fun i => p (g i)) hc (v.frame.degree.reindex g)
    (v.frame.budget.reindex g) (Word.reindex t.labels g) log S

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
