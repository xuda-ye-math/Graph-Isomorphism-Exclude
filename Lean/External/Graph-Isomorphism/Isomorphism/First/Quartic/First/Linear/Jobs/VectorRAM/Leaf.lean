module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Events

@[expose] public section

/-!
# Terminal executions contain no child visits

The last map changes only the type of the answer. A terminal transcript
therefore consists of one vector packet and the ordered list of short
requests, with their exact wire replies.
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

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

variable (a : Invocation U)

abbrev End (y : VectorJob a.R t e) := TerminalAnswer a.R t y.frame y.pair

def terminalSource (y : VectorJob a.R t e) (p : a.R.ShortProgram t.rules y.frame.Raw) :
    Regular.Layers.Source where
  d := d
  hd := hd
  v := (Visible.recursive y).word
  answer := vectorReply y.frame (p.run a.f)
  log := (p.requests a.f).map (direct a)

variable {z : a.X.Job} (c : Port z)

abbrev leaf (D : End a c.job) : Local a z (localWork t.other a.j) (localCalls t.other a.j) :=
  D.action (.inr z) (a.P.recall (.inr z)) c.finish c.sound

theorem leaf_captures {ok : Regular.Layers.Source → Prop} (D : End a c.job)
    (h : ok (terminalSource a c.job D.body)) :
    Captures a z (leaf a c D) ok := by
  refine ⟨(D.body.requests a.f).map (direct a),?_,?_⟩
  · refine ⟨(D.body.requests a.f).map Sum.inr,?_⟩
    simp only [leaf,TerminalAnswer.action,Query.requests_bind,Query.requests,List.append_nil]
    exact only_short a z _
  simp only [leaf,TerminalAnswer.action,c.input]
  erw [Query.run_bind,Query.run,c.output]
  exact h

end GI.Quartic.Large.Linear.Jobs.VectorRAM

