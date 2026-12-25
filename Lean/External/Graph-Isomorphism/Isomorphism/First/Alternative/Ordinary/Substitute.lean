module

public import Isomorphism.First.Alternative.Candidate.Source.Eval
public import Isomorphism.First.Caller.Resolve.Substitute
public import GIMachine.Driver.Growth

@[expose] public section

/-!
# Substitution of synchronous source blocks

A call may be replaced by an entire dialogue. Only replacements for
requests on the actual path are needed. The saved data word passed to
each replacement is bounded by the initial contents of that register
and the local work of the outer block.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source.Eval

open GI.RAM

variable {X Y E : Type*} {C : Channel X E} {D : Channel Y E}
    {p sub : Block} {s t : Stores E} {l : List X} {n B : ℕ}

theorem saved (h : Eval C p s t l n) (a : E) :
    ((t a).reg C.saved).length ≤ ((s a).reg C.saved).length + n := by
  induction h with
  | basic run _ => exact Driver.register_length (run a) _
  | call x w => simp [Channel.before,Channel.after]
  | seq _ _ ih jh => omega
  | branch _ _ ih => omega
  | stop => omega
  | step _ _ _ _ ih jh => omega

private theorem good_of_stop (same : C.stop = D.stop) (h : C.Good s) : D.Good s := by
  intro a
  rw [← same]
  exact h a

theorem substitute (h : Eval C p s t l n) (same : C.stop = D.stop) (a : E) (log : X → List Y)
    (resolve : ∀ x ∈ l, ∀ w : Bits, w.length ≤ ((s a).reg C.saved).length + n →
      ∃ m, Eval D sub (C.before x w) (C.after x w) (log x) m ∧ m ≤ B) :
    ∃ m, Eval D (p.substitute sub) s t (l.flatMap log) m ∧ m ≤ n*(B+1) := by
  induction h with
  | basic run ht =>
    exact ⟨_,.basic run (good_of_stop same ht),Nat.le_mul_of_pos_right _ (by omega)⟩
  | call x w =>
    obtain ⟨m,hr,hb⟩ := resolve x (List.mem_singleton_self _) w
      (by simp [Channel.before])
    rw [Block.substitute,List.flatMap_singleton,Nat.one_mul]
    exact ⟨m,hr,by omega⟩
  | seq left _ ih jh =>
    have growth := left.saved a
    obtain ⟨i,hi,bi⟩ := ih fun x hx w hw =>
      resolve x (List.mem_append_left _ hx) w (by omega)
    obtain ⟨j,hj,bj⟩ := jh fun x hx w hw =>
      resolve x (List.mem_append_right _ hx) w (by omega)
    rw [List.flatMap_append,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    exact ⟨_,hi.seq hj,by omega⟩
  | @branch b f p q s t l n ht _ ih =>
    obtain ⟨i,hi,bi⟩ := ih fun x hx w hw => resolve x hx w (by omega)
    rw [Nat.add_mul,Nat.one_mul]
    refine ⟨1+i,.branch ht ?_,by omega⟩
    cases f <;> exact hi
  | stop clean ht =>
    exact ⟨_,.stop (good_of_stop same clean) ht,by omega⟩
  | step clean ht body _ ih jh =>
    have growth := body.saved a
    obtain ⟨i,hi,bi⟩ := ih fun x hx w hw =>
      resolve x (List.mem_append_left _ hx) w (by omega)
    obtain ⟨j,hj,bj⟩ := jh fun x hx w hw =>
      resolve x (List.mem_append_right _ hx) w (by omega)
    rw [List.flatMap_append,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    exact ⟨_,.step (good_of_stop same clean) ht hi hj,by omega⟩

end GI.Graph.FirstPlans.Alternative.Candidate.Source.Eval
