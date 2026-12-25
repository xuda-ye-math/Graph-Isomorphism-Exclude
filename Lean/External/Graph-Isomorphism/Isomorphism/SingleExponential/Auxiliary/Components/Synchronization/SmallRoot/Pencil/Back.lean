module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencil.Trace
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencil.Demand

@[expose] public section

/-!
# The physical proper branch on the original centers
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part.SemisimpleCase

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open Double.Site Double.Site.Prepared
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open AnchorRAM


variable {C : ℕ} {α : Type} {Γ : Context α} {w : α → Site} {r : Hand}
    (x : ∀ i, SemisimpleCase C (w i) r)
    (h : Listed Γ (fun i => (x i).a.q) r (fun i => (x i).E))
    (v : CoverRAM.Display Γ (fun i => (x i).a.q.u) (fun i => (x i).occurrences))
    (Q : ∀ i, Question (x i).pencil.anchor)
    (R : ∀ i, GI.Auxiliary.SingleExponential.Operators.Relaxation
      (x i).level.chart (Q i) (x i).initial (x i).final)
    (e : ∀ i, (x i).outcome = .proper (Q i) (R i))
    (native : AnchorRAM.Moving.AtCenters Γ (fun i => (x i).a.q.u)
      (fun i => (x i).pencil.c) R)

include h v native

set_option maxHeartbeats 600000 in
theorem listed_returned :
    Listed Γ (fun i => (x i).a.q) r (fun i => (x i).returned (Q i) (R i) (e i)) := by
  have m := Synchronization.SmallRoot.centerDeckDisplay h
  exact PencilRAM.listed h v m (fun i => (x i).level)
    (fun i => derivedDeck_unitBase (x i).E (x i).a.q.gens (x i).a.q.top
      (x i).a.q.u (x i).a.q.faithful)
    (fun _ => le_rfl) (fun i => (x i).operators) (Q := Q) R
    (fun i => (x i).natural_of_proper (Q i) (R i) (e i)) native.get

theorem delivered_finish {c : ℕ} {f : entries.Steps c} :
    Reduction.Delivered f Γ w (fun i => (x i).a) (fun i => (x i).finish (Q i) (R i) (e i)) :=
  Part.succeeded (a := fun i => (x i).a)
    (listed_returned x h v Q R e native)
    (fun i => (x i).a.injectiveSuccess _ ((x i).injective (Q i) (R i) (e i)))

end GI.RAM.Auxiliary.SingleExponential.Components.Part.SemisimpleCase
