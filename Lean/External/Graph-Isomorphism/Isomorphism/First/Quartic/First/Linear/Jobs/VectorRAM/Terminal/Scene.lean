module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Input
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Installed

@[expose] public section

/-!
# Inputs at the end of the core walk

Each invocation uses the actual installed tariff and short-answer
oracle. Its visible packet is the original vector word. The lifts
and the endpoint of the walk are mathematical witnesses, so the
physical program must reconstruct the lifts from that same word.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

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

structure Schedule where
  tariff : ℕ → Raised.Plan
  width : ℕ → ℕ
  k : ℕ
  site : ∀ d (hd : 5 ≤ d), Installation (tariff d) (width d) hd k
  terminal : ∀ d (hd : 5 ≤ d) (a : Invocation (site d hd)),
    Prepared.Terminal a.R (tariff d) (width d)

abbrev actual (main : GI.CFSG.Factors) : Schedule where
  tariff d := plan (localPlan base 0 0 d) 0
  width d := width (localPlan base 0 0 d) 0
  k := 0
  site := installedAt main
  terminal _ _ := vectorTerminal main

variable {T : Schedule}

structure Scene (T : Schedule) where
  d : ℕ
  hd : 5 ≤ d
  a : Invocation (T.site d hd)
  y : VectorJob a.R (T.tariff d) (T.width d)
  s : CoreData y
  selected : y.problem.findCore = .inl s
  sourced : GI.Vector.Source.Sourced y.frame.action (vectorSize (T.tariff d) a.j)

namespace Scene

variable (x : Scene T)

abbrev parent := Jobs.Visible.recursive x.y
abbrev N := x.y.frame
abbrev pair := x.y.pair
abbrev S := x.s.2
abbrev size := vectorSize (T.tariff x.d) x.a.j
abbrev reps := Threshold.representatives x.S.gens x.size
abbrev sample := terminalSource x.a x.y (endAt x.a (T.terminal x.d x.hd x.a) x.y x.s).body

theorem stops : ¬Core.Divides x.parent := by
  rintro ⟨r,eq⟩
  have hs : x.parent.A.findCore = .inl x.s := x.selected
  rw [hs] at eq
  contradiction

end Scene

structure Input (Γ : Context α) (x : α → Scene T) : Prop where
  core : Core.Input Γ (fun i => (x i).parent)
  lifts : PermList Γ (fun i => (x i).S.gens.map (cover (x i).N))

theorem Input.reindex {x : α → Scene T} (h : Input Γ x) (f : β → α) :
    Input (Γ.reindex f) (fun i => x (f i)) :=
  ⟨h.core.reindex f,h.lifts.reindex f⟩

def Supports (T : Schedule) (s : Regular.Layers.Source) : Prop :=
  ∃ x : Scene T, s = x.sample

def Plays (T : Schedule) : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Scene T), Input Γ x →
    Regular.Layers.Plays Γ (fun i => (x i).sample.log) (fun i => (x i).sample.answer)

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM
