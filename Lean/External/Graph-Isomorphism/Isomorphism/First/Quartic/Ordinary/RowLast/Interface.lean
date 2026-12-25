module

public import Isomorphism.Enumeration.Graph
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Quartic.Ordinary.RowInitial.Installed

@[expose] public section

/-!
# The two late entry points use one routine

The direct visit and a duplicated visit have different semantic
continuations. Both receive the same row payload and preserve the
same caller stack convention.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan)
open GI.Quartic.Model.Installed (clipped localPlan)
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular GI.Quartic.Large.Linear
open GI.Quartic.OrdinaryRAM.Regular.Comparison

variable (main : GI.CFSG.Factors)

def LateReady (r : Routine) : Prop :=
  ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
    a.credit ≤ N → ∀ y, a.visited y →
      (∀ w, Frame.Remaining.direct (.layer (.rows w)) ∈ (a.site y).path →
        Start (Late.direct (a.site y) w).plan r GI.Enumeration.Table.reserve ((layerRoutine main).fee N) N) ∧
      (∀ z w, Frame.Remaining.double z (.layer (.rows w)) ∈ (a.site y).path →
        Start (Late.copy (a.site y) z w).plan r GI.Enumeration.Table.reserve ((layerRoutine main).fee N) N)

theorem starts_of_ready (compute : TableRAM.EnumerationComputes
    (fun _ hd => Matching.tables base.rates hd main.aut) Timing.work) (r : Routine) (late : LateReady main r) :
    InitializersExist main := by
  obtain ⟨first, hf⟩ := first_ready main compute
  refine ⟨first,r,?_⟩
  intro d hd a N hN y hy
  obtain ⟨direct,copy⟩ := late d hd a N hN y hy
  exact ⟨hf d hd a N hN y hy,direct,copy⟩

end GI.Quartic.Model.Reduced.Installed

