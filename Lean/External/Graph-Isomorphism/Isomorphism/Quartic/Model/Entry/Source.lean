module

public import Isomorphism.Quartic.Model.Entry.Loop
public import Isomorphism.First.Quartic.First.Replay.Compile

@[expose] public section

/-!
# A synchronous short block on the two caller formats

The caller can have an arbitrary saved word. Replay restores that
word exactly and the run records every requested question in order.
-/

noncomputable section

namespace GI.Quartic.Large.Entry

open GI.RAM GI.Faithful
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)
open GI.Graph.FirstPlans.Alternative.Promoted (held held_clean)
open GI.Quartic.Large.Replay

structure Source (k : ℕ) {c : Ordinary.Rules} (S : Solvers c) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (n : ℕ) (j : Internal d) (F : Ordinary.Frame j)
      (he : F.Exact), Entry F → j.Compact →
    ∀ (f : ∀ z : F.Request c, z.val.Reply) (L : ℕ),
    let q := (S d hd).expand j F he
    (∀ z : F.Request c, z.val.Good (f z)) →
    (∀ z ∈ q.requests f, (z.val.wireReply (f z)).length ≤ L) →
    ∀ w : Bits,
    ∃ m, Eval (shortChannel k n F f) code (held n (shortWord F) w)
      (held n (j.encodeReply (q.run f)) w) (q.requests f) m ∧
      m ≤ A*(n+2+d+(shortWord F).length+q.localCost f+(q.requests f).length+L+w.length)^b

namespace Replay

variable {c : Ordinary.Rules} {S : Solvers c} {k : ℕ} (R : Entry.Replay k S)

def coefficient := (R.A+200)*4^R.power

def exponent := 2*R.power+1

theorem price {m n t : ℕ} (hn : n+1 ≤ t) (h : m ≤ (n+1)*R.fee (4*t^2)) :
    m ≤ R.coefficient*t^R.exponent := by
  apply h.trans
  apply (Nat.mul_le_mul_right _ hn).trans
  rw [fee,coefficient,exponent,Nat.pow_succ t (2*R.power),Nat.mul_pow,← Nat.pow_mul]
  rw [Nat.mul_comm t,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]

def source : Source k S where
  code := block k R.code
  A := R.coefficient
  b := R.exponent
  run := by
    intro d hd n j F he hF hc f L q hf hl w
    let T := n+2+d+(shortWord F).length+q.localCost f+(q.requests f).length+L+w.length
    let M := 4*T^2
    let v := start F
    let C := shortChannel k n F f
    have h : Reached f q v q := .initial
    have hm : 2+d+q.localCost f+v.length+(q.requests f).length*(2*L+2) ≤ M := by
      rw [show v.length = (shortWord F).length + 1 from rfl]
      exact room
    have enter := Eval.basic (C := C)
      ((push_run n (shortWord F) w false).seq (R.turn_run hd he hF hc f hf n w v q h))
      (fun a => held_clean a _ _ _)
    obtain ⟨m,u,body,hb,hu⟩ := R.loop_run hd he hF hc f hf n w L M v q h hl hm
    let out := j.encodeReply (q.run f)
    have exit := Eval.basic (C := C)
      ((pop_run n out (record u w) false).seq (release_run n u w out))
      (fun a => held_clean a _ _ _)
    have run := enter.seq (body.seq exit)
    rw [List.nil_append,List.append_nil] at run
    refine ⟨_,run,?_⟩
    apply R.price (n := (q.requests f).length) (t := T) (by unfold T; omega)
    have hfee := R.fee_le (M := M) (x := 60+30*v.length+18*u.length)
      (y := 2+d+q.localCost f+v.length) (by omega) (by omega) (by omega)
    rw [Nat.succ_mul _ (R.fee (4*T^2))]
    unfold q M at *
    omega

end Replay

end GI.Quartic.Large.Entry
