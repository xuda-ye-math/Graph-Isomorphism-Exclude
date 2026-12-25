module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Board

@[expose] public section

/-!
# The matrix submission after the projected batch

The recorded grid is the exact result of the first query. Its validity
proves the finite check, and the standard shortness guarantee removes
the final clipping operation.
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

abbrev den := Setup.denominator (x := z.y.x)

theorem checked : Principal.test z.den z.b.i z.C z.cells = true :=
  Principal.test_of_good z.den z.b.i z.C z.cells z.pair z.good

def table : Grid z.y where
  M := z.b.M
  embed := z.b.i
  view := z.b.view
  bounded := z.b.bounds
  t := Principal.grid z.den z.b.i z.C z.cells z.checked
  visible := Principal.grid_visible z.den z.b.i z.C z.cells z.checked
  small := (Principal.grid_measure z.den z.b.i z.C z.cells z.checked z.b.bounds).trans
    (Principal.Enumeration.size_le z.y.x.d z.b.bounds.large)

abbrev submit (a : z.C.Grid) :=
  (Principal.Enumeration.submit z.setup.uniform z.den z.b.i z.b.bounds z.C z.pair z.y.simple a).body

theorem submit_eq : z.submit z.cells =
    z.table.service.body.bind (fun a => .done (z.b.M.clip a).data) := by
  dsimp only [submit,Principal.Enumeration.submit]
  erw [dite_eq_left z.checked]
  rfl

theorem plan_eq :
    z.plan = .charge (Principal.feeFor z.D z.y.x.size) (z.batch.bind z.submit) := by
  rfl

theorem log_eq : z.root.log z.plan = z.root.log z.batch ++ z.table.log := by
  rw [z.plan_eq]
  change z.root.log (z.batch.bind z.submit) = _
  erw [z.root.log_bind]
  change z.root.log z.batch ++ z.root.log (z.submit z.cells) = _
  erw [z.submit_eq,z.root.log_map]

theorem result_eq : z.result = z.table.reply := by
  have short := (z.root.valid z.table.service).2
  unfold result Case.emits
  rw [z.plan_eq]
  change Solvable.reply z.b.act ((z.batch.bind z.submit).run z.root.respond) = _
  erw [Query.run_bind]
  change Solvable.reply z.b.act ((z.submit z.cells).run z.root.respond) = _
  erw [z.submit_eq,Query.run_bind]
  change Solvable.reply z.b.act (z.b.M.clip (z.table.service.body.run z.root.respond)).data = _
  erw [GI.Vector.Affine.Frame.clip_eq _ (by
    rw [Nat.card_eq_fintype_card,← sq]
    exact short)]
  rfl

end Board

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

