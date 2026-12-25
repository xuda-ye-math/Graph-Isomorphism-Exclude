module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.Bridge

@[expose] public section

/-!
# Replaying local routing with arbitrary global callbacks

At a fixed external service the local view replaces each callback
by its actual returned value. This substitution is used for proofs
only. The global program always evaluates the real callbacks. Its
costs are exactly those of the local view plus every visited call.
-/

namespace GI.Faithful.Ordinary.Frame.Bridge

open GI.Bound GI.Tasks

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    (B : R.Bridge F C c) {I : Type*} {Ans : I → Type}
    (r : ∀ i, R.ShortProgram C (Ans i)) {α β : Type}

structure Replay (α : Type) where
  body : R.ShortProgram C α
  view : R.ShortAnswers C → F.ShortProgram c α
  visits : R.ShortAnswers C → List I
  equal : ∀ f, body.run f = (view f).run (B.see f)
  safe : ∀ f, ValidShort f body → ValidShort (B.see f) (view f) ∧
    ∀ i ∈ visits f, ValidShort f (r i)
  work : ∀ f, body.localCost f = (view f).localCost (B.see f) +
    ((visits f).map (fun i => (r i).localCost f)).sum
  calls : ∀ f, (body.requests f).length = ((view f).requests (B.see f)).length +
    ((visits f).map (fun i => ((r i).requests f).length)).sum

def short (p : F.ShortProgram c α) : B.Replay r α where
  body := B.lift p
  view _ := p
  visits _ := []
  equal := B.run p
  safe f h := ⟨B.valid f p h,fun _ h => False.elim (List.not_mem_nil h)⟩
  work f := (B.cost p f).trans (Nat.add_zero _).symm
  calls f := (B.length p f).trans (Nat.add_zero _).symm

def call (i : I) : B.Replay r (Ans i) where
  body := r i
  view f := .done ((r i).run f)
  visits _ := [i]
  equal _ := rfl
  safe f h := by
    refine ⟨fun _ hy => False.elim (List.not_mem_nil hy),?_⟩
    rintro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact h
  work _ := (Nat.zero_add _).symm
  calls _ := (Nat.zero_add _).symm

namespace Replay

variable {B r} (p : B.Replay r α)

def charge (n : ℕ) : B.Replay r α where
  body := .charge n p.body
  view f := .charge n (p.view f)
  visits := p.visits
  equal := p.equal
  safe := p.safe
  work f := by rw [Query.localCost,p.work,Query.localCost,Nat.add_assoc]
  calls := p.calls

def bind (k : α → B.Replay r β) : B.Replay r β where
  body := p.body.bind fun y => (k y).body
  view f := (p.view f).bind fun y => (k y).view f
  visits f := p.visits f ++ (k ((p.view f).run (B.see f))).visits f
  equal f := by rw [Query.run_bind,p.equal,Query.run_bind]; exact (k _).equal f
  safe f h := by
    unfold ValidShort at h
    rw [Query.requests_bind,p.equal] at h
    obtain ⟨ha,hb⟩ := p.safe f (fun z hz => h z (List.mem_append_left _ hz))
    obtain ⟨hc,hd⟩ := (k ((p.view f).run (B.see f))).safe f
      (fun z hz => h z (List.mem_append_right _ hz))
    constructor
    · unfold ValidShort
      rw [Query.requests_bind]
      exact fun z hz => (List.mem_append.mp hz).elim (ha z) (hc z)
    exact fun i hi => (List.mem_append.mp hi).elim (hb i) (hd i)
  work f := by
    simp only [Query.localCost_bind,p.equal,p.work,Replay.work (k _),List.map_append,List.sum_append]
    omega
  calls f := by
    simp only [Query.requests_bind,p.equal,List.length_append,p.calls,Replay.calls (k _),
      List.map_append,List.sum_append]
    omega

end Replay

end GI.Faithful.Ordinary.Frame.Bridge
