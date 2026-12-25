module

public import Isomorphism.First.Alternative.Candidate.Source.Boundaries

@[expose] public section

/-!
# Adaptive plans from interrupted source executions

The ordered list of synchronous calls determines the exact path down
the query tree, including all answers at dependent reply types. The
proof charges each entry separately and does not charge the deferred
child computations to the synchronous algorithm.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM GI.RAM.Driver GI.Graph.FirstPlans.Alternative.Direct

variable {k d : ℕ}

def Origin (n : ℕ) (B : Code) (e : Entry) (p : Program) (s : Stores (Context k d)) : Prop :=
  ∀ ⦃out : State → Bits → State⦄ ⦃m⦄,
    Batch (.seq p (finishPacket k)) s (fun a => out a.base a.tail) m →
    Emits k d (wrap k B) e out (12*n+8+m)

theorem start (B : Code) (x : Faithful.Input d) :
    Origin (k := k) (d := d) x.degree B (.start x.payload.encode) B.enter
      (live x.degree x.payload.encode) := by
  intro out m h s hs tail
  let a : Context k d := ⟨s,hs,tail⟩
  exact ((start_run a x).seq (h a)).mono (by omega)

theorem resume (B : Code) (n : ℕ) (word w : Bits) :
    Origin (k := k) (d := d) n B (.resume word (saved n w)) B.resume
      (fun a => (live n word a).set (buffer k).saved w) := by
  intro out m h s hs tail
  let a : Context k d := ⟨s,hs,tail⟩
  exact ((restart_run a n word w).seq (h a)).mono (by omega)

theorem ticks_le (e : Entry) : e.ticks ≤ 7 := by cases e <;> simp [Entry.ticks]

variable {P : Faithful.Parameters} {x : Faithful.Input d} {g : Replies P x}
    {B : Code} {e : Entry} {p : Program} {s : Stores (Context k d)} {n : ℕ}

theorem dialogue (q : Plan P x) (init : Origin x.degree B e p s)
    (h : Path (channel k x g) B.resume p s (live x.degree (x.encodeReply (q.run g)))
      (q.requests g) n) :
    ∃ m, Dialogue k (wrap k B) x g q e m ∧
      m ≤ n + (17*x.degree+20)*((q.requests g).length+1) := by
  induction q generalizing e p s n with
  | done a =>
    rw [Query.requests, Query.run] at h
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

end GI.Graph.FirstPlans.Alternative.Candidate.Source
