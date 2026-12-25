module

public import Isomorphism.First.Quartic.Large.Dialogue
public import Isomorphism.First.Alternative.Candidate.Source.Expansion

@[expose] public section

/-!
# Compiling a synchronous structural block

The source compiler supplies the entry and resume code and all control
bits. The channel below carries proposals at the quartic request scale.
Its memory layout and the adapters for storing the parent degree are
the existing ones.
-/

namespace GI.Quartic.Large

open GI.RAM GI.RAM.Driver
open GI.Graph.FirstPlans.Alternative.Direct (registers)
open GI.Graph.FirstPlans.Alternative.Candidate (Emits pending saved buffer)
open GI.Graph.FirstPlans.Alternative.Candidate.Source
  (Channel Context Origin Path Stores Eval live live_clean wrap lower factor
   start resume return_run suspend_run ticks_le price)

variable {k d : ℕ} {p : Faithful.Parameters}

/-- A suspension saves the continuation word next to an unchanged copy
of the parent's degree. -/
def channel (k : ℕ) (x : Faithful.Input d) (g : Replies p x) :
    Channel (Proposal p x) (Context k d) where
  saved := (buffer k).saved
  stop := (buffer k).temp
  apart := (buffer k).saved_temp
  request y := live x.degree y.val.payload.encode
  reply y := live x.degree (y.val.encodeReply (g y))
  request_clean _ a := live_clean a _ _
  reply_clean _ a := live_clean a _ _

theorem dialogue {x : Faithful.Input d} {g : Replies p x} {B : Code} {e : Entry}
    {u : Program} {s : Stores (Context k d)} {n : ℕ} (q : Plan p x)
    (init : Origin x.degree B e u s)
    (h : Path (channel k x g) B.resume u s (live x.degree (x.encodeReply (q.run g)))
      (q.requests g) n) :
    ∃ m, Dialogue k (wrap k B) x g q e m ∧
      m ≤ n + (17*x.degree+20)*((q.requests g).length+1) := by
  induction q generalizing e u s n with
  | done a =>
    rw [Query.requests,Query.run] at h
    cases h with
    | done run =>
      have emit : Emits k d (wrap k B) e (fun s tail => registers.returned s (x.encodeReply a) tail)
          (12*x.degree+8+(1+n+(2*x.degree+4))) :=
        init (run.seq (fun v => return_run v x.degree (x.encodeReply a)))
      refine ⟨_,.done emit,?_⟩
      have := ticks_le e
      rw [Query.requests,List.length_nil,Nat.zero_add,Nat.mul_one]
      omega
  | charge w q ih =>
    obtain ⟨m,run,bound⟩ := ih init h
    exact ⟨m,.charge w run,bound⟩
  | ask y cont ih =>
    rw [Query.requests,Query.run] at h
    cases h with
    | @ask _ _ _ _ w _ i j emit next =>
      have he : Emits k d (wrap k B) e (fun s tail =>
          pending k s tail y.val.payload.encode (saved x.degree w))
          (12*x.degree+8+(1+i+(5*x.degree+4))) :=
        init (emit.seq (fun v => suspend_run v x.degree y.val.payload.encode w))
      obtain ⟨m,run,bound⟩ := ih (g y) (resume B x.degree (y.val.encodeReply (g y)) w) next
      refine ⟨_,.ask he run,?_⟩
      have := ticks_le e
      rw [Query.requests,List.length_cons,Nat.mul_succ]
      omega

/-- Only the synchronous structural block is supplied. A source call
has unit cost and need not run the child or test its degree. -/
structure Algorithm (k : ℕ) {p : Faithful.Parameters}
    (S : ∀ d, 5 ≤ d → Expansion p d) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree)
      (hp : requestScale d < x.degree + 2) (g : Replies p x),
    (∀ y : Proposal p x, y.val.Good (g y)) →
    let q := (S d hd).expand x hs hp
    ∃ n, Eval (channel k x g) code (live x.degree x.payload.encode)
      (live x.degree (x.encodeReply (q.run g))) (q.requests g) n ∧
      n ≤ A * (x.degree + 2 + d + q.localCost g)^b

variable {S : ∀ d, 5 ≤ d → Expansion p d}

/-- The generated suspension code increases the exponent by one. -/
def Algorithm.dialogues (E : Algorithm k S) : Dialogues k S where
  body := lower k E.code
  A := factor E.code * E.A + 20*(E.A+1)
  b := E.b+1
  intervals := by
    intro d hd x hs hp g hg
    let q := (S d hd).expand x hs hp
    let B := GI.Graph.FirstPlans.Alternative.Candidate.Source.compile
      (buffer k).saved (buffer k).temp E.code
    obtain ⟨n,he,hn⟩ := E.run d hd x hs hp g hg
    obtain ⟨m,run,bound⟩ := dialogue (g := g) q (start B x) he.path
    exact ⟨m,run,bound.trans (price _ (by omega) he.length_le hn)⟩

end GI.Quartic.Large
