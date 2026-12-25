module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Installed
public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Result

@[expose] public section

/-!
# Installing both comparison arms from their initial calls

The two comparison programs are selected before the input degree.
Only the internal budget for the other calls depends on this degree.
Every actual row plan starts at one of the three sites covered by
`Comparison.Starts`. The installed layer routine and the frame
invariant then justify the common continuation of those plans.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Bound GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan)
open GI.RAM.First.Quartic.Inflation.Solvable (solver)
open GI.Quartic.Model.Installed (clipped localPlan)
open GI.Quartic.Large.Linear
open GI.Quartic.OrdinaryRAM.Regular


structure StartRoutines where
  first : Routine
  last : Routine
  active : Routine
  extra : Jobs.Kind → Block
  coefficient : ℕ
  exponent : ℕ

variable (main : GI.CFSG.Factors) (B : StartRoutines)

section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

def rowPrograms (t : Frame.Raised.Plan) :=
  Comparison.programs GI.Enumeration.Table.reserve t (Engine.traversal solver)
    (layerRoutine main) B.first B.last

def rowRoutines : Routines :=
  let p := rowPrograms main B (plan base 0)
  ⟨p.firstArm,p.lastArm,B.active,B.extra,B.coefficient,B.exponent⟩

abbrev startController := controller main (rowRoutines main B)

private theorem invariant_arms (t : Frame.Raised.Plan) (k d : ℕ)
    (find w : Monomial) (r : Tables.Rates) (c : ℕ → Monomial)
    (m : ℕ) (W : Engine.Traversal) (l e f : Routine) :
    let p := Comparison.programs m (plan t k) W l e f
    let q := Comparison.programs m (plan (Components.tariff t k find w r c d) k) W l e f
    p.firstArm = q.firstArm ∧ p.lastArm = q.lastArm :=
  ⟨rfl,rfl⟩

theorem rows_of_starts {d : ℕ} {hd : 5 ≤ d}
    (a : Invocation (installedAt main d hd)) (N : ℕ) (hN : a.credit ≤ N)
    (y : Frame.Mixed.Ticket a.R _) (hy : a.visited y)
    (hs : Comparison.Starts (a.site y) B.first B.last GI.Enumeration.Table.reserve
      ((layerRoutine main).fee N) N) :
    (a.site y).VisibleComparisons GI.Enumeration.Table.reserve (startController main B) N := by
  let p := rowPrograms main B (plan (localPlan base 0 0 d) 0)
  have eq := invariant_arms base 0 d GI.Vector.Homogeneous.Relative.corePrice
    (Model.Installed.work 0) (Model.Installed.rates 0) (Model.Installed.calls 0)
    GI.Enumeration.Table.reserve (Engine.traversal solver) (layerRoutine main) B.first B.last
  exact Invocation.visibleRows p a y hN (clipped base 0 main 0 d hd a y hy) rfl
    (layer_ready main (rowRoutines main B) a N hN y hy) hs eq.1 eq.2

structure StartsReady : Prop where
  starts : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
    a.credit ≤ N → ∀ y, a.visited y →
      Comparison.Starts (a.site y) B.first B.last GI.Enumeration.Table.reserve ((layerRoutine main).fee N) N
  active : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
    a.credit ≤ N → ∀ y, a.visited y →
      (a.site y).VisibleEquations GI.Enumeration.Table.reserve (startController main B) N
  extra : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
    a.credit ≤ N → Jobs.Visible.ActiveCases a GI.Enumeration.Table.reserve B.extra
      (B.coefficient * N ^ B.exponent)

theorem remaining_of_starts (h : StartsReady main B) : ∃ C : Routines, Remaining main C :=
  remaining_of_live main (rowRoutines main B)
    (fun d hd a N hN y hy => rows_of_starts main B a N hN y hy (h.starts d hd a N hN y hy))
    h.active h.extra

end

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

theorem enumeration_of_starts (h : StartsReady main B) : UniformEnumerationGI := by
  obtain ⟨C,hc⟩ := remaining_of_starts main B h
  exact enumeration_of_remaining main C hc

end GI.Quartic.Model.Reduced.Installed
