module

public import Isomorphism.Quartic.Model.Entry.Replay
public import Isomorphism.First.Quartic.First.Replay.Loop

@[expose] public section

/-!
# Exact replay at a reachable ordinary entry

The entry proof remains fixed while the answer transcript grows. An
ask adds exactly one call to the log and only the received answer to
the tape. No run at any other frame is used by induction.
-/

noncomputable section

namespace GI.Quartic.Large.Entry.Replay

open GI.RAM GI.Faithful
open GI.Graph.FirstPlans.Alternative.Candidate (buffer)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch Eval)
open GI.Graph.FirstPlans.Alternative.Promoted (held held_clean held_write held_ports)
open GI.Quartic.Large.Replay

variable {c : Ordinary.Rules} {S : Solvers c} {d k : ℕ} {j : Internal d}
    {F : Ordinary.Frame j} (R : Entry.Replay k S)

def power := max 1 R.b

def fee (M : ℕ) := (R.A+200)*M^R.power

theorem fee_le {x y M : ℕ} (hm : 0 < M) (hx : x ≤ 200*M) (hy : y ≤ M) :
    x + R.A*y^R.b ≤ R.fee M := by
  have h₁ : M ≤ M^R.power := Nat.le_self_pow (by unfold power; omega) _
  have h₂ := (Nat.pow_le_pow_left hy R.b).trans
    (Nat.pow_le_pow_right hm (le_max_right 1 R.b))
  rw [fee,Nat.add_mul,Nat.add_comm x]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₂) (hx.trans (Nat.mul_le_mul_left _ h₁))

variable (hd : 5 ≤ d) (he : F.Exact) (hF : Entry F) (hc : j.Compact)
    (f : ∀ z : F.Request c, z.val.Reply) (hf : ∀ z : F.Request c, z.val.Good (f z))

include hF hc hf

theorem turn_run (n : ℕ) (w v : Bits) (q : Task F c)
    (h : Reached f ((S d hd).expand j F he) v q) :
    Batch (turn k R.code) (held (k := k) (d := d) n v w)
      (held n (event q) (record v w))
      (1+(30*v.length+13)+R.A*(2+d+((S d hd).expand j F he).localCost f+v.length)^R.b) := by
  apply (archive_run n v w).seq
  intro a
  have u := R.run d hd j F he hF hc f hf v q h (held n [] (record v w) a)
    (held_ports a n _) (degree n _ a)
  rw [held_write,held_write] at u
  exact u

theorem loop_run (n : ℕ) (w : Bits) (L M : ℕ) (v : Bits) (q : Task F c)
    (h : Reached f ((S d hd).expand j F he) v q)
    (hl : ∀ z ∈ q.requests f, (z.val.wireReply (f z)).length ≤ L)
    (hm : 2+d+((S d hd).expand j F he).localCost f+v.length+
      (q.requests f).length*(2*L+2) ≤ M) :
    ∃ m u, Eval (shortChannel k n F f) (loop k R.code)
      (held n (event q) (record v w))
      (held n (false :: j.encodeReply (q.run f)) (record u w)) (q.requests f) m ∧
      m ≤ (q.requests f).length * R.fee M + 1 ∧ u.length ≤ M := by
  induction q generalizing v with
  | done a =>
    refine ⟨1,v,?_,?_,by omega⟩
    · exact .stop (fun a => held_clean a _ _ _) (top n _ _ false)
    · simp [Query.requests]
  | charge i q ih => exact ih v (.charged h) hl hm
  | ask z next ih =>
    let a := z.val.wireReply (f z)
    let t := record a v
    let q := next (f z)
    have ha : a.length ≤ L := hl z List.mem_cons_self
    have hq : Reached f ((S d hd).expand j F he) t q := .answered h
    rw [Query.requests,List.length_cons,Nat.succ_mul] at hm
    have ht : 2+d+((S d hd).expand j F he).localCost f+t.length+
        (q.requests f).length*(2*L+2) ≤ M := by
      rw [record_length]
      unfold q
      omega
    obtain ⟨m,u,r,hr,hu⟩ := ih (f z) t hq (fun z hz => hl z (List.mem_cons_of_mem _ hz)) ht
    let C := shortChannel k n F f
    have read := Eval.basic (C := C)
      (pop_run n (ShortRead.Second.question j.measure z.val) (record v w) true)
      (fun a => held_clean a _ _ _)
    have update := Eval.basic (C := C)
      ((advance_run n v w a).seq (R.turn_run hd he hF hc f hf n w t q hq))
      (fun a => held_clean a _ _ _)
    have body := read.seq ((Eval.call (C := C) z (record v w)).seq update)
    refine ⟨_,u,.step (fun a => held_clean a _ _ _) (top n _ _ true) body r,?_,hu⟩
    rw [Query.requests,List.length_cons,Nat.succ_mul _ (R.fee M)]
    have hfee := R.fee_le (M := M)
      (x := 1+(1+1+(1+1+(1+(26*v.length+37*a.length+43)+(1+(30*t.length+13))))))
      (y := 2+d+((S d hd).expand j F he).localCost f+t.length)
      (by omega) (by omega) (by omega)
    omega

end GI.Quartic.Large.Entry.Replay
