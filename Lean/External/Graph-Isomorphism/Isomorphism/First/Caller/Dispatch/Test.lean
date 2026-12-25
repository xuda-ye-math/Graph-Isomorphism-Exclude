module

public import Isomorphism.First.Caller.Dispatch.Interface

@[expose] public section

/-!
# Trace-preserving dispatch on a tagged result

A successful tag or an overflow tag is removed before invoking the
selected continuation. The absent transporter tag instead coincides
with the final answer, so no decoding or extra call is needed.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.First.Sweep

def select (a b : Block) :=
  Block.branch (.top 0) (.seq (.basic (.op (.pop 0))) a) (.seq (.basic (.op (.pop 0))) b)

def ifPresent (a : Block) :=
  Block.branch (.top 0) (.seq (.basic (.op (.pop 0))) a) (.basic .skip)

variable {Q : Type*} {P : Q → State → State → Prop}
    {s t : State} {a b : Block} {n : ℕ} {l : List Q} {w : Bits}

theorem strip (bit : Bool) (h : LocalRun P a (s.set 0 w) t l n) :
    LocalRun P (.seq (.basic (.op (.pop 0))) a) (s.set 0 (bit::w)) t l (1+1+n) := by
  have he := Executes.op (s.set 0 (bit::w)) (.pop 0)
  rw [Op.apply,State.set_here,List.tail_cons,State.set_set] at he
  exact LocalRun.after he.within h

theorem select_yes (b : Block) (h : LocalRun P a (s.set 0 w) t l n) :
    LocalRun P (select a b) (s.set 0 (true::w)) t l (3+n) := by
  obtain ⟨i,e,hi⟩ := strip true h
  refine ⟨1+i,.branch ?_,by omega⟩
  simpa only [Test.eval,State.set_here,List.headD_cons,ite_true] using e

theorem select_no (a : Block) (h : LocalRun P b (s.set 0 w) t l n) :
    LocalRun P (select a b) (s.set 0 (false::w)) t l (3+n) := by
  obtain ⟨i,e,hi⟩ := strip false h
  refine ⟨1+i,.branch ?_,by omega⟩
  simpa only [Test.eval,State.set_here,List.headD_cons,Bool.false_eq_true,ite_false] using e

theorem present (h : LocalRun P a (s.set 0 w) t l n) :
    LocalRun P (ifPresent a) (s.set 0 (true::w)) t l (3+n) := by
  obtain ⟨i,e,hi⟩ := strip true h
  refine ⟨1+i,.branch ?_,by omega⟩
  simpa only [Test.eval,State.set_here,List.headD_cons,ite_true] using e

theorem missing (a : Block) (s : State) :
    LocalRun P (ifPresent a) (s.set 0 [false]) (s.set 0 [false]) [] 2 := by
  refine ⟨1+1,.branch ?_,le_rfl⟩
  simpa [Test.eval] using Block.Eval.basic (port := P) (Executes.skip (s.set 0 [false]))

end GI.Graph.FirstPlans.Frame.Layers
