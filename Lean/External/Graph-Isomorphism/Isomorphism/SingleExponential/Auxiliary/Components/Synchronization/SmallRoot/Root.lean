module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Scan
public import Isomorphism.SingleExponential.Auxiliary.Components.Engine.Reduce
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Data

@[expose] public section

/-!
# The small-root branch of the synchronization tree

The handler first runs the direct simultaneous row test at the root deck.
Success is a full relaxation with one leaf over each center, and returns
the strict side at once. Failure is passed, together with the displayed
root deck, the child demand and the projection, to the operator and
radical tests of the small root.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {α : Type} {Γ : Context α} {w : α → Site} {c C : ℕ} {f : entries.Steps c}
    {d : ∀ i, Displayed (w i).x} {a : ∀ i, Part (w i)}

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

/-- A procedure for a small root whose direct root test has failed. -/
abbrev SmallFailed (c C : ℕ) :=
  ∀ {w : Site}, Displayed w.x → ∀ (a : Part w), a.Bounds →
    ∀ {r : Hand} (A : a.q.DemandAt r), A.Linear → A.size ≤ allowance w →
    ∀ S : Tree.SmallRoot A (Fintype.card w.j.X) C, ¬S.Passes a.q.gens →
      Reduction.Result a c

/-- The physical contract of a procedure for failed small roots. -/
def SmallFailed.Renders (k : SmallFailed c C) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
      {f : entries.Steps c} (a : ∀ i, Part (w i)) (h : ∀ i, (a i).Bounds)
      {r : Hand} (A : ∀ i, (a i).q.DemandAt r) (lin : ∀ i, (A i).Linear)
      (b : ∀ i, (A i).size ≤ allowance (w i))
      (S : ∀ i, Tree.SmallRoot (A i) (Fintype.card (w i).j.X) C)
      (n : ∀ i, ¬(S i).Passes (a i).q.gens),
    Input f Γ w d → Listed Γ (fun i => (a i).q) r A →
    CoverRAM.Display Γ (fun i => (a i).q.u) (fun i => (S i).deck) →
    Listed Γ (fun i => (a i).q) r (fun i => (S i).child) →
    Synchronization.Tree.ProjMap Γ (fun i => (S i).proj) →
    Reduction.Delivered f Γ w a
      (fun i => k (d i) (a i) (h i) (A i) (lin i) (b i) (S i) (n i))

variable (k : SmallFailed c C) (hk : k.Renders)

section

variable {w : Site} (d : Displayed w.x) (a : Part w) (h : a.Bounds)

open scoped Classical in
/-- The handler of the `smallRoot` branch. -/
def smallRoot {r : Hand} (A : a.q.DemandAt r) (lin : A.Linear)
    (b : A.size ≤ allowance w) (S : Tree.SmallRoot A (Fintype.card w.j.X) C) :
    Reduction.Result a c :=
  if t : S.Passes a.q.gens then
    a.success (S.lifted (a.q.localBasis r) a.q.gens a.q.top t)
      (S.lifted_successful (a.q.localBasis r) a.q.gens a.q.top t)
  else k d a h A lin b S t

end

variable (v : Input f Γ w d) (h : ∀ i, (a i).Bounds)
include v

include hk in
/-- The physical renderer of the `smallRoot` branch. -/
theorem smallRooted {r : Hand} (A : ∀ i, (a i).q.DemandAt r) (lin : ∀ i, (A i).Linear)
    (b : ∀ i, (A i).size ≤ allowance (w i))
    (S : ∀ i, Tree.SmallRoot (A i) (Fintype.card (w i).j.X) C)
    (u : Listed Γ (fun i => (a i).q) r A)
    (D : CoverRAM.Display Γ (fun i => (a i).q.u) (fun i => (S i).deck))
    (B : Listed Γ (fun i => (a i).q) r (fun i => (S i).child))
    (P : Synchronization.Tree.ProjMap Γ (fun i => (S i).proj)) :
    Reduction.Delivered f Γ w a
      (fun i => (a i).smallRoot k (d i) (h i) (A i) (lin i) (b i) (S i)) := by
  let T := fun i => (S i).Passes (a i).q.gens
  apply Reduction.Delivered.branch T
    (Synchronization.Tree.deckLevelSuccessfulBit u D (fun i => (S i).root.le))
  · let g := @Subtype.val α T
    have D' := D.weaken (e := g) (Δ := Γ.reindex g) ⟨id,fun _ _ => rfl⟩
    apply (succeeded (f := f) (a := fun i => a (g i))
      (Synchronization.Tree.listedLiftDemandDet (u.reindex g) D' (fun i => (S (g i)).root.le)
        (fun i => i.property))
      (fun i => (S (g i)).lifted_successful ((a (g i)).q.localBasis r) (a (g i)).q.gens
        (a (g i)).q.top i.property)).congr
    intro i
    rw [smallRoot,dite_eq_left i.property]
    rfl
  · let g := @Subtype.val α fun i => ¬T i
    apply (hk (fun i => a (g i)) (fun i => h (g i)) (fun i => A (g i))
      (fun i => lin (g i)) (fun i => b (g i)) (fun i => S (g i)) (fun i => i.property)
      (v.reindex g) (u.reindex g) (D.weaken (e := g) (Δ := Γ.reindex g) ⟨id,fun _ _ => rfl⟩)
      (B.reindex g) (P.reindex g)).congr
    intro i
    rw [smallRoot,dite_eq_right i.property]

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
