module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Uniform
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Screen
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Relations
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Rebase.HintQuestion
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Rebase.HintReply

@[expose] public section

/-!
# The ordinary question made by a reached projected command

The stage bound discharges the size guard. The caller prefixes the
short question by its root measure and the ordinary tag, and decodes
the actual wire reply using its original presentation.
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

abbrev Ask := Traversal.Command y.x.parent y.x.size (AffineSolve.Enumeration.rates (A y.x).baseRate)

abbrev coverData := Relative.presentation y.x.N
abbrev hint := y.x.S.terminal

abbrev allowed (w : y.Ask) :=
  w.val.measure y.coverData ≤ y.root.r.localPrice.bits.eval (Scales.mk y.x.d).P y.x.size

abbrev question (w : y.Ask) := (GI.Faithful.Ordinary.Table.request y.coverData w.val).encode
abbrev response (w : y.Ask) :=
  w.val.problem.response (addAuxiliary y.coverData w.val.extra) (y.root.respond w)

variable (w : y.Ask) (hw : y.allowed w)

def request : y.x.a.R.Request (T.tariff y.x.d).rules :=
  ⟨y.hint.request w.val w.small,Terminal.allowed w (A y.x).limits hw⟩

theorem issue : y.root.issue w = [direct y.x.a (y.request w hw)] := by
  change ((Terminal.convert (A y.x).limits w).requests y.x.a.f).map (direct y.x.a) = _
  unfold Terminal.convert
  erw [dite_eq_left hw]
  rfl

theorem respond :
    y.root.respond w = y.hint.recover w.val w.small (y.x.a.f (y.request w hw)) := by
  change (Terminal.convert (A y.x).limits w).run y.x.a.f = _
  unfold Terminal.convert
  erw [dite_eq_left hw]
  rfl

end Case

namespace Given

variable (h : Given Γ y)
include h

theorem request (w : ∀ i, (y i).Ask) (hw : ∀ i, (y i).allowed (w i))
    (word : Word Γ (fun i => (y i).question (w i))) :
    Word Γ (fun i => ((y i).request (w i) (hw i)).val.encode) :=
  Rebase.hintQuestion (fun i => (y i).coverData) (fun i => (y i).hint)
    (fun i => (w i).val) (fun i => (w i).small) h.ambient.core.data.columns.gens
    (h.ambient.relations (fun i => (y i).ordered)) h.ambient.lifts word

theorem projected (w : ∀ i, (y i).Ask) (hw : ∀ i, (y i).allowed (w i))
    (word : Word Γ (fun i => (y i).question (w i))) :
    Layers.Plays Γ (fun i => (y i).root.issue (w i))
      (fun i => (y i).response (w i)) := by
  let q := fun i => (y i).request (w i) (hw i)
  have sent := h.request w hw word
  have head := (Word.bit Γ false).append (h.ambient.core.data.measure.put.append sent)
  have play := Layers.Plays.ask head (fun i => (q i).val.wireReply ((y i).x.a.f (q i)))
  have decoded : Layers.Plays Γ (fun i => [direct (y i).x.a (q i)])
      (fun i => (y i).response (w i)) := by
    apply play.finish
    intro β e answer
    have result := Rebase.hintResponse (fun i => (y (e i)).coverData)
      (fun i => (y (e i)).hint) (fun i => (w (e i)).val) (fun i => (w (e i)).small)
      (fun i => (y (e i)).x.a.f (q (e i))) (fun i => (y (e i)).x.a.hf (q (e i)))
      (sent.reindex e) answer
    apply result.congr
    intro i
    unfold Case.response
    rw [(y (e i)).respond (w (e i)) (hw (e i))]
  exact decoded.congr (fun i => ((y i).issue (w i) (hw i)).symm) (fun _ => rfl)

end Given

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

