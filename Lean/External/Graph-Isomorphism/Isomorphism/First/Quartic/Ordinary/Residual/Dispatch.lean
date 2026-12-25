module

public import Isomorphism.First.Quartic.Ordinary.Residual.Driver

@[expose] public section

/-!
# Dispatch on the node tag

One bit selects the ordinary or auxiliary body. Removing this bit is
part of the program, so the selected handler receives just its payload.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Tasks
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval Batch)

universe u v

def openCode (code : Block) := Block.seq (.basic (.op (.pop 0))) code

def dispatch (regular auxiliary : Block) :=
  Block.branch (.top 0) (openCode auxiliary) (openCode regular)

variable {B : Branch.{u,v,0}} {Q : Type} {R : Q → Type}
    {W : Wire B R} {P : B.Program R} {f : ∀ z, R z} {x : B.Node} {k d : ℕ}

theorem discard (b : Bool) (w : Bits) :
    Batch (E := Context k d) (.op (.pop 0)) (slot (b :: w)) (slot w) 1 := by
  intro a
  have run := Executes.op (a.base.set 0 (b::w)) (.pop 0)
  rw [Op.apply,State.set_here,List.tail_cons,State.set_set] at run
  exact run.within

theorem Wire.Local.selected {regular auxiliary : Block} {b : Bool} {w : Bits} {n m : ℕ}
    (h : W.Local P f x k d (if b then auxiliary else regular) w n)
    (bound : 3 + n ≤ m) :
    W.Local P f x k d (dispatch regular auxiliary) (b :: w) m := by
  obtain ⟨l,t,run,ht,hc,he⟩ := h
  refine ⟨l,1+(1+1+t),?_,by omega,hc,he⟩
  have a : Eval (W.channel P f x k d) (openCode (if b then auxiliary else regular))
      (slot (b::w)) (slot (W.result P f x)) l (1+1+t) :=
    .seq (.basic (discard b w) (W.clean P f x k d w)) run
  apply Eval.branch (f := b) (fun _ => rfl)
  cases b <;> exact a

end GI.Quartic.OrdinaryRAM
