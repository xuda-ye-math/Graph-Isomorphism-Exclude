module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Small.Displacements
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Solver

@[expose] public section

/-!
# Solving and translating a single coset

Run the verified solvable affine algorithm on the restricted problem.
The old representative is multiplied on the right after lifting all
successful generators through the subgroup inclusion. Failure remains
the same failure bit.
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

variable {x : α → Scene T}

open GI.FiniteAlgebra.Dispatch (Result)

namespace Scene

variable (x : Scene T)

abbrev shifted (w : x.N.G) := Enumerate.shift x.S.gens x.pair w
abbrev equation (w : x.N.G) := Direct.equation x.S.solvable_restriction (x.shifted w)

def subproblem (ordered : x.N.points.Nodup) (w : x.N.G) : Solvable.Job :=
  ⟨x.subgroup ordered,x.equation w⟩

abbrev child (w : x.N.G) := Enumerate.child x.S.gens x.S.solvable_restriction x.pair w
abbrev translated (w : x.N.G) := Result.shift x.H.subtype w (x.child w).answer

theorem offsets (ordered : x.N.points.Nodup) (w : x.N.G) :
    (x.subproblem ordered w).toFrame.rows
      ((x.subproblem ordered w).N.gens.map (x.subproblem ordered w).x.f) =
    x.rows (x.S.gens.map x.delta) :=
  congrArg x.rows (x.projected x.delta)

end Scene

namespace Input

variable (h : Input Γ x) (ordered : ∀ i, (x i).N.points.Nodup)
    (w : ∀ i, (x i).N.G) (hw : Scan.Table Γ (fun i => cover (x i).N (w i)))

include h ordered hw

theorem subproblem :
    Solvable.Input Γ (fun i => (x i).subproblem (ordered i) (w i)) := by
  exact ⟨h.subgroup ordered,h.deltas.congr (fun i => ((x i).offsets (ordered i) (w i)).symm),
    h.goal w hw⟩

theorem child :
    Word Γ (fun i => Solvable.reply ((cover (x i).N).comp (x i).H.subtype)
      ((x i).child (w i)).answer) :=
  Solvable.solver (h.subproblem ordered w hw)

theorem translated :
    Word Γ (fun i => vectorReply (x i).N ((x i).translated (w i))) :=
  Solvable.shift (n := fun i => (x i).parent.n)
    (G := fun i => (x i).N.G) (H := fun i => (x i).H)
    (fun i => cover (x i).N) (fun i => (x i).H.subtype)
    w (fun i => ((x i).child (w i)).answer) h.core.data.degree hw
    (h.child ordered w hw)

end Input

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

