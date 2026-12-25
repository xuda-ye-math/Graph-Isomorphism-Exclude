module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Board

@[expose] public section

/-!
# Branches of a projected cell

The singular cases issue no request. In the regular case the leaf is
always correct on the service fixed by the root, so clipping the short
answer does not change it.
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

open Layers
open Affine.Induced

namespace Board

variable (z : Board A)

variable (i j : z.Row)

def trivial := z.left i = 0 ∨ z.right j = 0

theorem degenerate (h : z.trivial i j) :
    z.root.log (z.cell i j) = [] ∧
      (z.cells (i,j)).data = (shortCut z.C.child (z.left i) (z.right j)).data := by
  rw [z.cell_value i j]
  unfold cell
  erw [singular z.C.child h]
  exact ⟨rfl,rfl⟩

variable (hn : ¬z.trivial i j)

def request : z.C.child.VectorPair :=
  ⟨z.left i,z.right j,(not_or.mp hn).1,(not_or.mp hn).2⟩

theorem regular_eq :
    z.cell i j = (z.ask (z.request i j hn)).bind fun x => .done (z.C.child.clip x) := by
  unfold cell
  erw [regular z.C.child (not_or.mp hn).1 (not_or.mp hn).2]
  rfl

theorem child_log :
    z.root.log (z.ask (z.request i j hn)) = z.root.log (z.cell i j) := by
  rw [z.regular_eq i j hn]
  exact (z.root.log_map _ _).symm

theorem child_answer :
    (z.cells (i,j)).data = (z.ask (z.request i j hn)).run z.root.respond := by
  erw [z.cell_value,z.regular_eq i j hn,Query.run_bind,Query.run]
  exact GI.Vector.Affine.Frame.clip_eq _ (z.exact _).2

end Board

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

