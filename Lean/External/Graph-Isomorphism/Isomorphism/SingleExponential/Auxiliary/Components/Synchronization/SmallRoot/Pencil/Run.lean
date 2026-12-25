module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencil.Model
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Injective
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.MovingDispatch

@[expose] public section

/-!
# Solving the derived comparisons and returning to the center deck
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


section

variable (j : Arrows.RuleJob)

scoped instance finiteScalars : Finite j.K :=
  Finite.of_injective j.e.equivFun j.e.equivFun.injective

scoped instance finiteCorner : Finite j.C :=
  Finite.of_injective j.c.equivFun j.c.equivFun.injective

scoped instance finiteSpace : Finite j.V :=
  Finite.of_injective j.v.equivFun j.v.equivFun.injective

end

variable {C : ℕ} {w : Site} {r : Hand} (x : SemisimpleCase C w r)

def outcome : Moving.Outcome x.level.chart x.pencil.anchor x.initial x.final
    w.j.degree x.pencil.width w.j.p :=
  Moving.run (f := w.x) x.base x.occurrences.rep x.level.reach x.generators x.generated
    x.pencil.anchor x.pencil.v x.pencil.c x.initial x.final
    x.read_initial x.read_final x.proper x.d

theorem natural : Natural (N := x.occurrences.action.stabilizer x.base) x.outcome.question :=
  Moving.run_natural (f := w.x) x.base x.occurrences.rep x.level.reach x.generators x.generated
    x.pencil.anchor x.pencil.v x.pencil.c x.initial x.final
    x.read_initial x.read_final x.proper x.d

section Proper

variable (Q : Question x.pencil.anchor)
    (R : GI.Auxiliary.SingleExponential.Operators.Relaxation
      x.level.chart Q x.initial x.final) (e : x.outcome = .proper Q R)

include e in
theorem natural_of_proper :
    Natural (N := x.occurrences.action.stabilizer x.base) Q := by
  have h := x.natural
  rw [e] at h
  exact h

set_option maxHeartbeats 640000 in
/-- The output has a single row for each original center. -/
def returned : x.a.q.DemandAt r :=
  demand x.E x.level (derivedDeck_unitBase x.E x.a.q.gens x.a.q.top x.a.q.u x.a.q.faithful)
    x.centers le_rfl (x.a.q.localBasis r) x.operators (Q := Q) R (x.natural_of_proper Q R e)

theorem injective : Function.Injective (x.returned Q R e).c :=
  deckCenter_injective x.E (centerDeck_J x.E x.a.q.gens x.a.q.top)

def finish {c : ℕ} : Reduction.Result x.a c :=
  x.a.success (x.returned Q R e) (x.a.injectiveSuccess _ (x.injective Q R e))

end Proper

def result {c : ℕ} (hc : 10*C+8017 ≤ c) : Reduction.Result x.a c :=
  x.a.movingResult x.level.reach x.outcome x.retained
    x.pencil_width x.occurrences_bound x.hs hc (fun Q R e => x.finish Q R e)

end GI.RAM.Auxiliary.SingleExponential.Components.Part.SemisimpleCase
