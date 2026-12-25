module

public import Isomorphism.First.Alternative.Candidate.Source.Batch

@[expose] public section

/-!
# Synchronous calls in a structured block

The source sees an ordinary call with the saved data word preserved.
The cost of the call itself is one. A derivation gives a real execution
of the original block for every caller state, with an ordered call log.
The control register must be empty at instruction boundaries.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM

variable {X E : Type*}

inductive Eval (C : Channel X E) : Block → Stores E → Stores E → List X → ℕ → Prop
  | basic {p s t n} (run : Batch p s t n) (ht : C.Good t) :
      Eval C (.basic p) s t [] n
  | call (x : X) (w : Bits) : Eval C .call (C.before x w) (C.after x w) [x] 1
  | seq {p q s t u l r n m} (left : Eval C p s t l n) (right : Eval C q t u r m) :
      Eval C (.seq p q) s u (l ++ r) (1+n+m)
  | branch {b : Test} {f : Bool} {p q s t l n} (test : ∀ a, b.eval (s a) = f)
      (run : Eval C (if f then p else q) s t l n) :
      Eval C (.branch b p q) s t l (1+n)
  | stop {b : Test} {p s} (clean : C.Good s) (test : ∀ a, b.eval (s a) = false) :
      Eval C (.loop b p) s s [] 1
  | step {b : Test} {p s t u l r n m} (clean : C.Good s)
      (test : ∀ a, b.eval (s a) = true) (body : Eval C p s t l n)
      (more : Eval C (.loop b p) t u r m) :
      Eval C (.loop b p) s u (l ++ r) (1+n+m)

def Channel.port (C : Channel X E) (a : E) (x : X) (s t : State) : Prop :=
  ∃ w, s = C.before x w a ∧ t = C.after x w a

namespace Eval

variable {C : Channel X E} {p : Block} {s t : Stores E} {l : List X} {n : ℕ}

theorem good (h : Eval C p s t l n) : C.Good t := by
  induction h with
  | basic _ ht => exact ht
  | call x w => exact C.after_good x w
  | seq _ _ _ ihr => exact ihr
  | branch _ _ ih => exact ih
  | stop clean _ => exact clean
  | step _ _ _ _ _ iht => exact iht

theorem synchronous (h : Eval C p s t l n) (a : E) :
    ∃ m, Block.Eval (C.port a) p (s a) (t a) m l ∧ m + l.length ≤ n := by
  induction h with
  | basic run _ =>
    obtain ⟨m,exec,hm⟩ := run a
    exact ⟨m,.basic exec,by simpa⟩
  | call x w => exact ⟨0,.call ⟨w,rfl,rfl⟩,by simp⟩
  | seq _ _ ih jh =>
    obtain ⟨_,hl,bl⟩ := ih
    obtain ⟨_,hr,br⟩ := jh
    exact ⟨_,.seq hl hr,by rw [List.length_append]; omega⟩
  | branch test _ ih =>
    obtain ⟨m,he,hb⟩ := ih
    exact ⟨1+m,.branch (by rw [test a]; exact he),by omega⟩
  | stop _ test => exact ⟨_,.stop (test a),by simp⟩
  | step _ test _ _ ih jh =>
    obtain ⟨_,hl,bl⟩ := ih
    obtain ⟨_,hr,br⟩ := jh
    exact ⟨_,.step (test a) hl hr,by rw [List.length_append]; omega⟩

theorem length_le (h : Eval C p s t l n) : l.length ≤ n := by
  induction h with
  | basic => simp
  | call => simp
  | seq _ _ ih jh => rw [List.length_append]; omega
  | branch _ _ ih => omega
  | stop => simp
  | step _ _ _ _ ih jh => rw [List.length_append]; omega

end Eval

end GI.Graph.FirstPlans.Alternative.Candidate.Source
