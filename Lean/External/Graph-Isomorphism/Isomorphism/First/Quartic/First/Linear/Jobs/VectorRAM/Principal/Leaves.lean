module

public import Isomorphism.SingleExponential.Ordinary.Principal
public import GIReduce.Bound.Enumeration.Ordinary.Source.Weight
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Chief
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Scalar.Finish

@[expose] public section

/-!
# Recovering terminal vectors from displayed chief tables

The table restricts the answers to the projective transporter. Recovering
the original vector transporter then uses the recorded scalar correction
on exactly these coset words.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, RelativePoint (d i)}

theorem RelativeShownAt.finish (w : RelativeShownAt Γ z) (a : ∀ i, (z i).M.Raw)
    (good : ∀ i, (z i).grid.Good (Fintype.card (z i).P) (a i))
    (answer : Word Γ (fun i => Solvable.reply (z i).u (a i))) :
    Word Γ (fun i => Solvable.reply (z i).u
      (GI.Vector.Affine.Frame.Coordinate.finish (z i).C.simple (z i).y (a i))) := by
  refine Scalar.finish w.data (fun i => (z i).view) (fun i => (z i).C.simple)
    (fun i => (z i).y) w.left w.right a answer ?_ (fun i => (good i).2)
  intro i
  exact ((good i).1.trans ((z i).engine.solutions (z i).y)).le.trans
    ((z i).engine.chart.projective (z i).y)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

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

open Layers
open Affine.Induced

variable {z : α → Board A}

namespace Known

variable (h : Known Γ z)

include h

theorem shown (p : ∀ i, (z i).C.child.VectorPair)
    (hl : Word Γ (fun i => Elimination.row (z i).C.child.coords.tests (p i).source))
    (hr : Word Γ (fun i => Elimination.row (z i).C.child.coords.tests (p i).target)) :
    Affine.Terminal.RelativeShownAt Γ (fun i => (z i).point (p i)) := by
  refine ⟨h.input.ambient.core.degree,h.input.ambient.core.scale,h.last.child,?_,hl,hr,?_⟩
  · exact Affine.ChiefScan.survey h.last.child (fun i => (z i).v) Affine.ChiefScan.refine
      (fun i => (z i).D.series) (fun i => (z i).settled)
  · exact ⟨_,h.input.size,fun i => (z i).D.series.sourced_weight
      ((z i).b.sourced.child (z i).C) (z i).model⟩

end Known

theorem leaves (compute : Grid.Computes A) (render : Affine.Terminal.RelativeRendersAt) :
    Leaves A := by
  intro α Γ z h p hl hr
  have shown := h.shown p hl hr
  have run := compute h.input (fun i => (z i).chiefGrid (p i)) (shown.packet render)
  simp only [Board.leaf_log,Board.leaf_answer]
  apply run.finish
  intro β e answer
  exact (shown.reindex e).finish (fun i => (z (e i)).raw (p (e i)))
    (fun i => (z (e i)).valid (p (e i))) answer

theorem linear_of_render (compute : Grid.Computes A)
    (render : Affine.Terminal.RelativeRendersAt) : LinearStage A :=
  linear compute (leaves compute render)

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

