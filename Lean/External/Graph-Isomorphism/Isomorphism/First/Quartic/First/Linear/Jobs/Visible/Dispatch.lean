module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Gate
public import Isomorphism.First.Quartic.First.Linear.Jobs.Switch

@[expose] public section

/-!
# Vector dispatch on the ordinary callback channel

The gate reads a vector packet without changing the channel state.
On a zero input it emits the final answer and makes no calls. Otherwise
the nonzero handler sees exactly the original input. The ordered label
log is unchanged in either execution.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Transport.Gate

open GI.RAM GI.Tasks GI.Quartic.OrdinaryRAM
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch Eval)

variable (g : Gate) {m d : ℕ}

def program (m : ℕ) (next : Block) : Block :=
  .seq (.basic (g.code (4 + m))) (select (.basic .skip) next)

def work (q : Query) : ℕ := g.A * (q.word.length + 1)^g.b

theorem batch (q : Query) :
    Batch (g.code (4 + m)) (OrdinaryRAM.slot (k := m) (d := d) q.word)
      (OrdinaryRAM.slot q.prepared) (g.work q) := by
  intro a
  exact g.runs (4 + m) q a.base (fun i hi => a.ports.2 i (by omega))

private theorem discard (b : Bool) (w : Bits) :
    Batch (.op (.pop 0)) (OrdinaryRAM.slot (k := m) (d := d) (b :: w))
      (OrdinaryRAM.slot w) 1 := by
  intro a
  have h := Executes.op (a.base.set 0 (b :: w)) (.pop 0)
  rw [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at h
  exact h.within

universe u v

variable {B : Branch.{u,v,0}} {Q : Type} {R : Q → Type}
    (W : Wire B R) (P : B.Program R) (f : ∀ z, R z) (x : B.Node)
    (next : Block) (q : Query)

theorem zero (h : q.trivial) :
    Eval (W.channel P f x m d) (g.program m next)
      (OrdinaryRAM.slot q.word) (OrdinaryRAM.slot q.trivialReply) [] (1 + g.work q + (1 + (1 + 1 + 1))) := by
  have run := g.batch (m := m) (d := d) q
  rw [Query.prepared,ite_eq_left h] at run
  refine Eval.seq (.basic run (W.clean P f x m d _)) ?_
  apply Eval.branch (n := 1+1+1) (f := true) (fun _ => rfl)
  refine Eval.seq (.basic (discard true _) (W.clean P f x m d _)) ?_
  exact .basic (fun _ => (Executes.skip _).within) (W.clean P f x m d _)

theorem nonzero (h : ¬q.trivial) {out : Bits} {l : List (Wire.Label B Q x)} {n : ℕ}
    (body : Eval (W.channel P f x m d) next
      (OrdinaryRAM.slot q.word) (OrdinaryRAM.slot out) l n) :
    Eval (W.channel P f x m d) (g.program m next)
      (OrdinaryRAM.slot q.word) (OrdinaryRAM.slot out) l (1 + g.work q + (1 + (1 + 1 + n))) := by
  have run := g.batch (m := m) (d := d) q
  rw [Query.prepared,ite_eq_right h] at run
  refine Eval.seq (.basic run (W.clean P f x m d _)) ?_
  apply Eval.branch (n := 1+1+n) (f := false) (fun _ => rfl)
  exact Eval.seq (.basic (discard false _) (W.clean P f x m d _)) body

end GI.Quartic.Large.Linear.Jobs.Transport.Gate
