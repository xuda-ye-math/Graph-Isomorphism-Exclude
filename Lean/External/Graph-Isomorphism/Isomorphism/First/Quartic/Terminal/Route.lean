module

public import Isomorphism.First.Quartic.Terminal.Listed
public import Isomorphism.First.Quartic.LabelStack.Branch

@[expose] public section

/-!
# Reachable and unreachable cluster pairs

A negative transporter test suppresses all requests. The other branch
uses the representative chosen by the deterministic transporter.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Cluster

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula GI.Tables

variable (C : Cluster)

def output := C.T.D.wire (C.task.run C.T.D.B.f)

def log := C.task.requests C.T.D.B.f

abbrev Reachable := {C : Cluster // C.reachable = true}
abbrev Missing := {C : Cluster // C.reachable = false}

def matched (q : Reachable) : Matched :=
  ⟨q.val,q.val.transport.get q.property,(Option.some_get q.property).symm⟩

theorem missing (q : Missing) : q.val.transport = none := by
  have h : q.val.transport.isSome = false := q.property
  cases e : q.val.transport with
  | none => rfl
  | some z => rw [e] at h; contradiction

theorem unavailable :
    Run (fun q : Missing => q.val.T.D.B) (fun q => q.val.input)
      (fun q => q.val.output) (fun q => q.val.log) := by
  have h : Run (fun q : Missing => q.val.T.D.B) (fun q => q.val.input)
      (fun _ => [false]) (fun _ => []) := Run.basic (fun _ _ => Word.bit _ false)
  refine h.congr (fun _ => rfl) ?_ ?_
  · intro q
    have hn := missing q
    unfold transport at hn
    rw [output,task,Label.Point.pair,hn]
    rfl
  · intro q
    have hn := missing q
    unfold transport at hn
    rw [log,task,Label.Point.pair,hn]
    rfl

theorem run (test : Transform input (fun C => [C.reachable]))
    (count : Transform Matched.input (fun A => Codec.nat.put A.lifts.length))
    (select : Transform Choice.input Choice.output) :
    Run (fun C : Cluster => C.T.D.B) input output log := by
  have yes := (Matched.run count select).pull matched
  apply (Run.onFlag (B := fun C : Cluster => C.T.D.B) (x := input)
    (y := output) (l := log) reachable yes unavailable).after
  intro α Γ e hw
  exact (test e hw).append hw

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Cluster
