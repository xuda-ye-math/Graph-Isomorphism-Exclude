module

public import GIMachine.Graph.Recovery.Registers
public import Isomorphism.SingleExponential.Controller

@[expose] public section

/-!
# Zero memory on both exits of the graph controller

The public witness theorem exposes register one only. Here the unpriced
trace retains the full exit state. Determinism transfers the existing
witness bound to this trace without changing the witness program.
-/

namespace GI.Graph.Controller

open RAM RAM.GraphControl

variable {n A k : ℕ} {ctx : Interface} {body : Block}
  {G H : SimpleGraph (Fin n)} {r t : Rows n}

theorem clean_trace (hd : 31 ≤ ctx.degree) (solver : Rooted.Solves ctx body A k)
    (hr : Presents r G) (ht : Presents t H)
    {f : StringSolver (internalDegree r t)} (hf : Compressed f) :
    ∃ final work qs,
      Block.Eval (ctx.port f) (ofRooted hd solver).code
        (State.initial (encodeInput r t)) final work qs ∧ final.mem = fun _ => false := by
  by_cases e : actualDegree r t = 0
  · obtain ⟨w,scan,_⟩ := inspect_run r t
    rw [e, ones_zero, State.set_eq _ (show (State.initial (encodeInput r t)).reg 1 = [] from rfl)] at scan
    have done := (readUnary_exec (State.initial (encodeInput r t)) (show 0 ≠ 2 by decide)
      n ((Codec.rowPair n).put (r,t)) rfl).seq
      (emitIdentity_exec _ n (by simp [State.initial]) (by simp [State.initial])
        (by simp [State.initial]))
    exact ⟨_,_,[],.seq (.basic scan) (.branch (.basic done)),rfl⟩
  have pos := Nat.pos_of_ne_zero e
  obtain ⟨q,done,run⟩ := Greedy.traversal_run hd solver hr ht pos hf
  obtain ⟨answer,_,out⟩ := Greedy.base_verdict hd hr done
  have blank : RunsTo GraphControl.blank (anchored ctx.degree r t)
      (Greedy.base ctx.degree r t (Greedy.Matching.empty G H)) (blankFee n) :=
    blank_run hd hr ht
  have prep := prepareRoots_run (deg := ctx.degree) (by omega) hr ht
  have comparison := (Greedy.ExecutesAt.basic prep).seq
    ((Greedy.ExecutesAt.basic blank).seq (run.seq (.basic out)))
  obtain ⟨_,qs,ev,_⟩ := (Greedy.ExecutesAt.basic
    (components_run (deg := ctx.degree) (by omega) hr ht)).seq comparison
  obtain ⟨cost,exec,_⟩ := with_edges (i := ctx.degree) (by omega) (by omega) hr ht pos ev
  exact ⟨_,cost,qs,exec,rfl⟩

end GI.Graph.Controller

namespace GI.SingleExponential

open GI.Graph GI.Graph.Rooted GI.RAM GI.RAM.Recovery

variable (I : PayloadImplementation (channel 40 le_rfl))

/-- Every execution of this linked controller on valid rows can be placed
inside a shifted bank and followed by the fixed sweep. -/
theorem call_reusable {n limit : ℕ} {G H : SimpleGraph (Fin n)} {r s : Rows n}
    (hr : Presents r G) (hs : Presents s H) {out : Bits}
    (run : RunsIn (graphProgram I.program) (encodeInput r s) out limit)
    (gap : ℕ) (saved : State) :
    let p := graphProgram I.program
    RunsTo (reusable p (width p) gap)
      (First.Restrict.Shift.embed gap saved (State.initial (encodeInput r s)))
      (First.Restrict.Shift.embed gap saved (cleanOutput out))
      (1 + limit + (width p * (2*limit+2) + 1)) := by
  obtain ⟨f,short,exec⟩ := I.implements (show 5 ≤ internalDegree r s from le_max_left _ _)
  obtain ⟨final,work,qs,ev,mem⟩ := Controller.clean_trace (register (deg := 40) le_rfl)
    (body_solves le_rfl) hr hs short
  obtain ⟨m,hm,_⟩ := ev.realize exec
  obtain ⟨c,t,halt,hout,hcost⟩ := run
  have h : Executes (graphProgram I.program) (State.initial (encodeInput r s)) final m := hm
  obtain ⟨rfl,rfl⟩ := h.halts.unique halt
  rw [← hout]
  refine (reuse h.within mem gap saved).mono ?_
  have hl : (encodeInput r s).length + m ≤ limit := by omega
  exact Nat.add_le_add (by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)

end GI.SingleExponential
