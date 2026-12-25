module

public import Isomorphism.First.Quartic.LabelStack.Rules
public import Isomorphism.First.Quartic.LabelCells.Alternatives
public import Isomorphism.First.Quartic.Terminal.Input
public import GIMachine.First.Quartic.LabelStack.Layout

@[expose] public section

/-!
# Terminal and alternative replies

A point first removes the frame around its index. A completed
alternative batch is merged in its original order and returns without
making another request.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Quartic.Restriction GI.Tables GI.Tables.Label
open Terminal

namespace Leaf

def input (t : TerminalInput) := pair t.header
  (pair (Codec.nat.put t.p.atPoint.val) (rect t.D.S.base t.L t.B t.c))

def enter := rule (fun t : TerminalInput => t.D.B) input (fun t => .done t.output) TerminalInput.log

theorem effective (h : TerminalInput.Executes) : Effective enter := by
  apply effective_rule
  refine (h.after ?_).before ?_
  · intro α Γ f hx
    obtain ⟨hh,hy⟩ := readPair hx
    obtain ⟨hi,ht⟩ := readPair hy
    exact writePair hh (hi.append ht)
  · intro α Γ f hx
    exact done_word hx

end Leaf

structure Gather where
  D : Domain
  I : Type
  jobs : List I
  call : I → D.B.Cmd (Answer D.H)

namespace Gather

variable (z : Gather)

def replies := frames (fun i => z.D.wire ((z.call i).run z.D.B.f)) z.jobs

def input := pair z.D.header z.replies

def task := Label.alternatives z.D.S z.jobs z.call

def action := Jump.done (z.D.wire (z.task.run z.D.B.f))

def finish := rule (fun z : Gather => z.D.B) input action (fun _ => [])

theorem log :
    z.task.requests z.D.B.f = z.jobs.flatMap (fun i => (z.call i).requests z.D.B.f) :=
  LabelCells.alternatives_log D jobs call z

theorem effective : Effective finish := by
  apply effective_rule
  apply Run.basic
  intro α Γ f h
  exact done_word (LabelCells.alternatives_reply D jobs call f h)

end Gather

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
