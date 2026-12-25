module

public import Isomorphism.First.Alternative.Short.Source.Plan
public import Isomorphism.First.Alternative.Short.Number.Program
public import Isomorphism.First.Alternative.Ordinary.Blocks

@[expose] public section

/-!
# The synchronous short-request channel

An ordinary operation sends the original pair of wreath packets. A
fixed local program converts the packets and forwards the resulting
single internal request. Its continuation data is never inspected.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.RAM GI.Faithful Candidate Candidate.Source

variable {k d : ℕ} {B : Family}

def shortChannel (k n : ℕ) {j : Internal d} {c : Ordinary.Rules} (F : Ordinary.Frame j)
    (f : ∀ z : F.Request c, z.val.Reply) : Channel (F.Request c) (Context k d) where
  saved := (buffer k).saved
  stop := (buffer k).temp
  apart := (buffer k).saved_temp
  request z := live n z.val.encode
  reply z := live n (z.val.wireReply (f z))
  request_clean _ a := live_clean a _ _
  reply_clean _ a := live_clean a _ _

theorem live_zero (n : ℕ) (v : Bits) (a : Context k d) : (live n v a).reg 0 = v := by
  rw [← live_write a n v,State.set_here]

structure ShortCompiler where
  code : ℕ → Program
  A : ℕ
  b : ℕ
  run : ∀ k d (r : Short d) (s : State), (∀ i, 32+k ≤ i → s.reg i = []) →
    RunsTo (code k) (s.set 0 r.encode) (s.set 0 r.internal.payload.encode) (A*r.measure^b)

def shortCompiler : ShortCompiler := Classical.choice (show Nonempty ShortCompiler from by
  obtain ⟨P,A,b,H⟩ := ShortRead.program
  exact ⟨P,A,b,H⟩)

namespace ShortCompiler

variable (P : ShortCompiler)

def call (k : ℕ) := Block.seq (.basic (P.code k)) .call

theorem batch (n : ℕ) (r : Short d) (w : Bits) :
    Batch (P.code k) (held (k := k) (d := d) n r.encode w)
      (held n r.internal.payload.encode w) (P.A*r.measure^P.b) := by
  intro a
  have h := P.run k d r (held n [] w a) (fun i hi => (held_ports a n w).2 i (by omega))
  rw [held_write,held_write] at h
  exact h

theorem step (x : Faithful.Input d) (t : Terminal x cutMonomial) (hs : 1 ≤ x.degree)
    (f : B.Responses x) (z : t.frame.Request B.rules) (w : Bits) :
    let C := shortChannel k x.degree t.frame (B.cutAnswers t hs f)
    Eval (firstChannel k B x f) (P.call k) (C.before z w) (C.after z w)
      ((B.convert t hs z).requests f) (1+P.A*z.val.measure^P.b+1) := by
  let j : B.strategy.params.First x := Ordinary.asFirst t B.operation hs z
  have e := Eval.basic (C := firstChannel k B x f) (P.batch x.degree z.val w)
    (fun a => held_clean a _ _ _)
  have u := e.seq (Eval.call (C := firstChannel k B x f) j w)
  change Eval _ _ _ (held x.degree (z.val.wireReply (B.cutAnswers t hs f z)) w) _ _
  rw [B.cut_wire t hs f z]
  exact u

end ShortCompiler
end GI.Graph.FirstPlans.Alternative.Promoted
