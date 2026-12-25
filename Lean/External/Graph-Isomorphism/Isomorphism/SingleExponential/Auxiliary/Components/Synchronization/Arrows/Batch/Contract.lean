module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Large
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Large
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Visible

@[expose] public section

/-!
# Contract of the relaxed large-level comparison
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open Double.Site Double.Site.Prepared

/-- A procedure on the failed relaxed tests at a large level. -/
abbrev ThinFailed (c : ℕ) :=
  ∀ {w : Site}, Displayed w.x → ∀ (a : Part w), a.Bounds →
    ∀ {r : Hand} (A : a.q.DemandAt r), A.Linear →
    Tree.SquarePaid A (Fintype.card w.j.X) (allowance w) →
    1 ≤ Fintype.card w.j.X →
    Tree.ThinFailure A a.q.gens (Fintype.card w.j.X) largeLevelC →
      Reduction.Result a c

/-- In addition to the child list and projection, the renderer sees the relaxation
that was tested at this level. -/
def ThinFailed.Renders {c : ℕ} (k : ThinFailed c) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
      {f : entries.Steps c} (a : ∀ i, Part (w i)) (h : ∀ i, (a i).Bounds)
      {r : Hand} (A : ∀ i, (a i).q.DemandAt r) (lin : ∀ i, (A i).Linear)
      (b : ∀ i, Tree.SquarePaid (A i) (Fintype.card (w i).j.X) (allowance (w i)))
      (hs : ∀ i, 1 ≤ Fintype.card (w i).j.X)
      (F : ∀ i, Tree.ThinFailure (A i) (a i).q.gens (Fintype.card (w i).j.X) largeLevelC),
    Input f Γ w d → Listed Γ (fun i => (a i).q) r A →
    CoverRAM.Display Γ (fun i => (a i).q.u) (fun i => (F i).F.deck) →
    Listed Γ (fun i => (a i).q) r (fun i => (F i).F.child) →
    Synchronization.Tree.ProjMap Γ (fun i => (F i).F.proj) →
    Arrows.Visible Γ (fun i => (a i).q) r (fun i => (F i).F.child) (fun i => (F i).v) →
    Reduction.Delivered f Γ w a
      (fun i => k (d i) (a i) (h i) (A i) (lin i) (b i) (hs i) (F i))

end GI.RAM.Auxiliary.SingleExponential.Components.Part
