module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Branches

@[expose] public section

/-!
# Projecting the outcome of the installed screen

The outer charge and the inner cost for constructing a perfect
section both disappear from the request log.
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

open GI.Bound GI.Tables
variable {T : Schedule}

open GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic
open GI.Vector.Homogeneous.Relative
open GI.Position.Batches
open GI.FiniteAlgebra

open GI.Quartic.OrdinaryRAM.Regular

namespace Screen

variable {A : Settings T} {y : α → Case A}

namespace Case

variable (y : Case A)

abbrev emits (q : y.root.Dialog y.b.M.Raw) :=
  Solvable.reply y.b.act (q.run y.root.respond)

theorem route_eq :
    y.log = y.root.log (y.route y.outcome) ∧ y.answer = y.emits (y.route y.outcome) := by
  unfold log answer
  rw [y.stage_eq]
  exact ⟨rfl,rfl⟩

theorem completed (z : y.b.x.Reply) (hz : y.outcome = .inl z) :
    y.log = [] ∧ y.answer = Solvable.reply y.b.act z.answer := by
  have h := y.route_eq
  rw [hz] at h
  exact h

theorem origin (w : PLift y.Wide) (v : y.b.M.V) (hv : y.b.x.origin = some v)
    (he : y.outcome = .inr (.linear v hv,w)) :
    let q := (y.linear (y.vectors w.down v hv)).body
    y.log = y.root.log q ∧ y.answer = y.emits q := by
  have h := y.route_eq
  rw [he] at h
  exact h

theorem section_eq (w : PLift y.Wide) (s : y.b.x.Seed)
    (hn : ¬ GI.Vector.Affine.Principal y.b.M.action y.b.x.f)
    (he : y.outcome = .inr (.perfect s hn,w)) :
    let q := (y.perfect s hn).body
    y.log = y.root.log q ∧ y.answer = y.emits q := by
  have h := y.route_eq
  rw [he] at h
  exact h

end Case

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

