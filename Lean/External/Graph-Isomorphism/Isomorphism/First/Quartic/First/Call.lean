module

public import Isomorphism.First.Quartic.First.Plan
public import Isomorphism.First.Quartic.First.Short
public import GIMachine.Encoding.Skip

@[expose] public section

/-!
# Internalizing a single first-pass request

Remove the unary presentation measure from the short question. Then
number and compress the two packets with the certified short compiler.
The response already has the correct encoding. All steps preserve the
caller's saved word.
-/

noncomputable section

namespace GI.Quartic.Large.ShortBlock

open GI.RAM GI.Faithful
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Context Eval Batch live)
open GI.Graph.FirstPlans.Alternative.Promoted
  (ShortCompiler held held_write held_clean live_spare)

variable {c : Ordinary.Rules} {k d : ℕ}

theorem held_empty (n : ℕ) (v : Bits) :
    held (k := k) (d := d) n v [] = live n v := by
  funext a
  exact State.set_eq _ (live_spare a n v)

theorem strip (n m : ℕ) (r : Short d) (w : Bits) :
    Batch (skipUnary 0) (held (k := k) (d := d) n (ShortRead.Second.question m r) w)
      (held n r.encode w) (2*m+3) := by
  intro a
  have h := skipUnary_exec (i := 0)
    ((held n [] w a).set 0 (ShortRead.Second.question m r)) m r.encode (State.set_here ..)
  rw [State.set_set,held_write,held_write] at h
  exact h.within

def call (P : ShortCompiler) (k : ℕ) : Block := .seq (.basic (skipUnary 0)) (P.call k)

def ticks (P : ShortCompiler) (m i : ℕ) := 1+(2*m+3)+(1+P.A*i^P.b+1)

theorem step (P : ShortCompiler) (hd : 5 ≤ d) (e : ℕ) (layers : Bound.Monomial)
    {x : Faithful.Input d} (t : Terminal x cutMonomial) (hs : 1 ≤ x.degree)
    (f : Responses (Exact.parameters c e layers) x) (z : t.frame.Request c) (w : Bits) :
    let C := shortChannel k x.degree t.frame (cutAnswers hd e layers t hs f)
    Eval (firstChannel k x f) (call P k) (C.before z w) (C.after z w)
      ((Exact.convert hd e layers t hs z).requests f)
      (ticks P t.promote.measure z.val.measure) := by
  let j := Exact.asFirst hd e layers t hs z
  have h := Eval.basic (C := firstChannel k x f)
    (strip x.degree t.promote.measure z.val w) (fun a => held_clean a _ _ _)
  have b := Eval.basic (C := firstChannel k x f) (P.batch x.degree z.val w)
    (fun a => held_clean a _ _ _)
  have r := h.seq (b.seq (Eval.call (C := firstChannel k x f) j w))
  change Eval _ _ _ (held x.degree (z.val.wireReply (cutAnswers hd e layers t hs f z)) w) _ _
  rw [cut_wire hd e layers t hs f z]
  exact r

theorem ticks_bound (P : ShortCompiler) {m i N : ℕ} (hn : 0 < N) (h : m+i ≤ N) :
    ticks P m i ≤ (P.A+8)*N^(max 1 P.b) := by
  have hN : N ≤ N ^ max 1 P.b := Nat.le_self_pow (by omega) _
  have hi := Nat.mul_le_mul_left P.A
    ((Nat.pow_le_pow_left (show i ≤ N by omega) P.b).trans
      (Nat.pow_le_pow_right hn (le_max_right 1 P.b)))
  rw [ticks,Nat.add_mul]
  omega

end GI.Quartic.Large.ShortBlock
