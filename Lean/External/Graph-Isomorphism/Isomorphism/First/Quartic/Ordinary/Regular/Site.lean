module

public import Isomorphism.SingleExponential.Ordinary.Timing
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Format

@[expose] public section

/-!
# Opening the actual quartic regular handler

The continuation map here is the one used by the mixed execution at
this ticket. Both identities below refer to the semantic program, with
all children evaluated by well-founded recursion, and not to an
independent specification of the dialogue.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

structure Site where
  d : ℕ
  hd : 5 ≤ d
  e : ℕ
  k : ℕ
  j : Internal d
  R : Frame j
  t : Raised.Plan
  table : Rules
  top : Rules
  S : Core t hd k
  h : Bounds t e table top
  T : ConfinedEquations hd k top
  L : Handlers R S e table
  W : AuxWire L.X
  y : Mixed.Ticket R e
  f : R.ShortAnswers t.rules

namespace Site

variable (a : Site)

abbrev B := Mixed.family a.R a.e a.L.X
abbrev node : a.B.Node := .inl a.y
abbrev P := program a.S a.h a.T a.L
abbrev wire := a.W.wire a.R a.e a.t.rules
abbrev go := a.P.recall a.node
abbrev Job := a.y.frame.Remaining a.y.exact a.hd a.k
abbrev fee := a.t.fee.eval (Scales.mk a.d).F a.y.job.measure

def stages := a.y.frame.layers a.y.exact a.hd a.S.affine a.S.bounded a.fee

def rest := remaining a.S a.h.toCoverage a.y a.go a.L.linear a.L.orbit
  (a.L.compare a.y a.go)

def primary := raisedTop a.h a.T a.y.exact
  ((a.S.scope a.h.paths a.y).after a.y.frame.selfScope)

def secondary (z : GeneratorCoset a.y.frame.Fiber) :=
  raisedTop a.h a.T (a.y.frame.original_top a.y.exact z)
    ((a.S.scope a.h.paths a.y).after (a.y.frame.copyScope z))

def leg := (a.S.kit a.j).pick (a.S.scope a.h.paths a.y)
  (a.S.ports a.h.paths a.y a.L.X) a.rest a.primary a.secondary

def answer : a.y.frame.Services a.y.exact a.hd a.k :=
  fun q => (a.leg q).body.run a.f

def path : List a.Job := a.stages.requests a.answer

def visits (q : a.Job) := (a.leg q).visits a.f

def external (q : a.Job) := (a.leg q).body.requests a.f

theorem used (q : a.Job) (hq : q ∈ a.path) : q.Inside :=
  a.y.frame.layers_inside a.y.exact a.hd a.S.affine a.S.bounded a.fee a.answer q hq

theorem trace : a.path.flatMap a.visits = a.P.trace a.node a.f := rfl

theorem opened :
    a.P.execute a.node =
      (a.stages.substitute (fun q => (a.leg q).body)).bind (fun y => .done y) := by
  rw [Branch.Program.unfold_execute]
  rfl

theorem requests : a.path.flatMap a.external = (a.P.execute a.node).requests a.f := by
  erw [a.opened,Query.requests_bind,Query.requests,List.append_nil,Query.requests_substitute]
  rfl

theorem result :
    a.wire.result a.P a.f a.node = a.y.job.encodeReply (a.stages.run a.answer) := by
  erw [Wire.result,a.opened,Query.run_bind,Query.run,Query.run_substitute]
  rfl

end Site

end GI.Quartic.OrdinaryRAM.Regular

