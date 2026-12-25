module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Reduced.Realization
public import Isomorphism.First.Quartic.Ordinary.Residual.LayerReady

@[expose] public section

/-!
# The three remaining interfaces at the installed controller

The layer program is fixed by its existence proof, independently of the
other arms. Every occurrence below uses its saved-register allowance.
The selected rates, exit power, register budget and upper traversal are
those of the graph program. The auxiliary cases refer to the same history
and root as the two ordinary arms.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan)
open GI.RAM.First.Quartic.Inflation.Solvable (solver)
open GI.Quartic.Model.Installed (layer sources)
open GI.Quartic.Large.Linear

structure Routines where
  early : Regular.Routine
  late : Regular.Routine
  active : Regular.Routine
  extra : Jobs.Kind → Block
  coefficient : ℕ
  exponent : ℕ

variable (main : GI.CFSG.Factors)

section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

def layerRoutine : Regular.Routine :=
  Classical.choose (layer base main 0 GI.Enumeration.Table.reserve)

abbrev installedAt (d : ℕ) (hd : 5 ≤ d) :=
  install main (sources base 0 main 0) d hd

variable (B : Routines)

def components : Components :=
  ⟨layerRoutine main,B.early,B.late,B.active,B.extra,B.coefficient,B.exponent⟩

abbrev controller :=
  (components main B).controller (Engine.traversal solver) GI.Enumeration.Table.reserve
    (Invocation.exitPower (plan base 0))

theorem layer_ready {d : ℕ} {hd : 5 ≤ d} (a : Invocation (installedAt main d hd))
    (N : ℕ) (hN : a.credit ≤ N) :
    ∀ y, a.visited y →
      (a.site y).VisibleLayers GI.Enumeration.Table.reserve Regular.visibleFormat (controller main B) N :=
  fun y hy => Classical.choose_spec (layer base main 0 GI.Enumeration.Table.reserve)
    d hd a N hN y hy (controller main B) rfl

/-- The input and reply encoders, the scheduler and all three budgets
are fixed here. The programs precede the degree and the invocation. -/
structure Remaining : Prop where
  rows : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
    a.credit ≤ N → ∀ y, a.visited y →
      (a.site y).VisibleComparisons GI.Enumeration.Table.reserve (controller main B) N
  active : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
    a.credit ≤ N → ∀ y, a.visited y →
      (a.site y).VisibleEquations GI.Enumeration.Table.reserve (controller main B) N
  extra : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
    a.credit ≤ N → Jobs.Visible.Cases a.I a.P a.f GI.Enumeration.Table.reserve B.extra a.reached
      (B.coefficient * N ^ B.exponent)

theorem ready_of_remaining (h : Remaining main B) :
    Ready main solver (components main B) := by
  intro d hd a N hN
  exact ⟨layer_ready main B a N hN,h.rows d hd a N hN,h.active d hd a N hN,
    h.extra d hd a N hN⟩

end

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

theorem enumeration_of_remaining (B : Routines) (h : Remaining main B) : UniformEnumerationGI :=
  enumeration_of_components main (components main B) (ready_of_remaining main B h)

end GI.Quartic.Model.Reduced.Installed
