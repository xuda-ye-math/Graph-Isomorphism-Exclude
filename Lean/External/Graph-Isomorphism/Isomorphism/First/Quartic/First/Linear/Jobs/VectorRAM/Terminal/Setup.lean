module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Uniform
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Index

@[expose] public section

/-!
# The tariff and table source at each cyclic endpoint

The endpoint selects between the concrete bounded coset computation
and the affine terminal. The charge on the selected query changes
neither the requested words nor the answer.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Endgame

open GI.RAM.First GI.RAM.First.Image
open GI.Quartic.Model.Reduced.Installed
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Bound GI.Tables
variable {T : Schedule}

structure Setup (x : Scene T) where
  r : Rates
  baseRate : Rates
  work : Monomial
  calls : Monomial
  grant : Reserve.Grants (T.tariff x.d) Relative.corePrice
    (Threshold.rate (T.tariff x.d) r baseRate work calls) x.a.j
  get : Terminal.Enumeration.MatchProvider r x.d
  price : AffineSolve.Enumeration.Uniform x.d r baseRate work calls

namespace Scene

variable (x : Scene T)

abbrev merged (h : x.reps ≠ []) :=
  (Threshold.merge x.S.gens x.S.solvable_restriction x.pair h).answer

abbrev smallWord (h : x.reps ≠ []) := vectorReply x.N (x.merged h)

def setup (x : Scene (actual main)) : Setup x where
  r := Row.Enumeration.publicFamily 0 x.d
  baseRate := Row.Enumeration.base 0
  work := Row.Enumeration.time 0
  calls := Row.Enumeration.count 0
  grant := budgetGrants base 0 Relative.corePrice (GI.Quartic.Model.Installed.work 0)
    (GI.Quartic.Model.Installed.calls 0 x.d) (GI.Quartic.Model.Installed.rates 0) x.a.j
  get := Row.Enumeration.provider main 0 x.hd
  price := vector_rate 0 x.hd

end Scene

namespace Setup

variable {x : Scene T} (a : Setup x)

abbrev site := T.site x.d x.hd

abbrev term : Prepared.Terminal x.a.R (T.tariff x.d) (T.width x.d) :=
  Threshold.fromTables (site (x := x)).S (site (x := x)).h.paths a.grant a.get a.price

abbrev sample := terminalSource x.a x.y (endAt x.a a.term x.y x.s).body

abbrev limits :=
  RelativeRate.budget_limits a.grant x.y.problem x.y.reached (site (x := x)).S.models
    (site (x := x)).S.estimates (site (x := x)).h.paths x.S.terminal
    (Threshold.index_bound x.S (site (x := x)).S (site (x := x)).h.paths x.y.reached)

abbrev affine := AffineSolve.Enumeration.vector x.hd (site (x := x)).S.models a.get a.price x.S
  x.y.bounded x.pair

abbrev overflow := terminalSource x.a x.y (Terminal.run a.limits a.affine.body)

theorem small (h : x.reps ≠ []) :
    a.sample.log = [] ∧ a.sample.answer = x.smallWord h := by
  dsimp only [sample,endAt,term,Threshold.fromTables]
  erw [dite_eq_right h]
  exact ⟨rfl,rfl⟩

theorem large (h : x.reps = []) :
    a.sample.log = a.overflow.log ∧ a.sample.answer = a.overflow.answer := by
  dsimp only [sample,endAt,term,Threshold.fromTables]
  erw [dite_eq_left h]
  exact ⟨rfl,rfl⟩

end Setup

theorem Scene.sample_eq (x : Scene (actual main)) : x.sample = x.setup.sample := by
  dsimp only [Scene.sample,Setup.sample,Setup.term,Scene.setup,Setup.site,actual,vectorTerminal]

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM
