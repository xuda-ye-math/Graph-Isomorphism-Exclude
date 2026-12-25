module

public import Isomorphism.Rooted.Iteration

@[expose] public section

/-!
# The bounded layer loop

A single loop reduces a unary counter initialized from the source
component order. Every round updates the same fixed bank. In particular
the size bound on the visible words does not compound across layers.
-/

namespace GI.Graph.Rooted

open RAM RAM.Rooted Pair

variable {n deg w k m : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n}
    {r t : Rows n} {saved : Bits} {f : StringSolver (internalDegree r t)}

theorem input_order : order (input deg r t saved a b G H) = n := ones_length n

theorem input_view (mask : Bits) :
    viewAt (input deg r t saved a b G H) mask = view G H mask := by
  rw [viewAt,input_order]
  rfl

namespace Engine

variable (E : Engine deg) (hd : 40 ≤ deg)
    (T : Trial G H a b w (internalDegree r t) m) (hf : Compressed f)

def loop : Block := .loop (.nonempty 36) E.iteration

include T hf in
theorem run_one (saved : Bits) (c : Checkpoint G H a b w k) (j : ℕ) (hj : j+1 ≤ n) :
    ∃ (z : Checkpoint G H a b w (k+1)) (qs : List (Request (internalDegree r t))),
      Run (channel deg hd) f E.iteration (c.state (input deg r t saved a b G H) (j+1))
        (z.state (input deg r t saved a b G H) j) (E.roundFee n) qs ∧
      qs.length = 3 ∧ ∀ q ∈ qs, Fits w q := by
  obtain ⟨u,v,y,z,R,hm,hx,hy⟩ := c.next T hf
  refine ⟨z,[u,v,y],?_,rfl,?_⟩
  · have r := E.iteration_run hd (input_empty hd (by decide))
      (c.ready (saved := saved) (r := r) (t := t) hd _ hj) (c.packed hd _) hf T.small
      (q₁ := u) (q₂ := v) (q₃ := y) (by rw [input_view]; exact R)
    rw [input_view] at r
    unfold Checkpoint.state
    rw [hm,hx,hy]
    exact r
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact R.fitFirst
    · exact R.fitSecond
    · exact R.fitThird

include T hf in
theorem run_loop (saved : Bits) (j : ℕ) (c : Checkpoint G H a b w k) (eq : k+j = m) :
    ∃ (z : Checkpoint G H a b w m) (qs : List (Request (internalDegree r t))),
      Run (channel deg hd) f E.loop (c.state (input deg r t saved a b G H) j)
        (z.state (input deg r t saved a b G H) 0) (j*(E.roundFee n + 1)+1) qs ∧
      qs.length = 3*j ∧ ∀ q ∈ qs, Fits w q := by
  induction j generalizing k with
  | zero =>
    rw [Nat.add_zero] at eq
    subst k
    rw [Nat.zero_mul]
    exact ⟨c,[],Run.stop rfl,rfl,fun q hq => (List.not_mem_nil hq).elim⟩
  | succ j ih =>
    have hj : j+1 ≤ n := by have := T.count; omega
    obtain ⟨u,ps,step,len,fit⟩ := E.run_one hd T hf saved c j hj
    obtain ⟨z,qs,tail,count,size⟩ := ih u (by omega)
    refine ⟨z,ps ++ qs,?_,?_,fun q hq => (List.mem_append.mp hq).elim (fit q) (size q)⟩
    · have cond : (Test.nonempty 36).eval (c.state (input deg r t saved a b G H) (j+1)) =
          true := by simp [Test.eval,Checkpoint.state,frame,ones_succ]
      exact (Run.step cond step tail).mono (by rw [Nat.succ_mul]; omega)
    · rw [List.length_append,len,count,Nat.mul_succ]
      omega

end Engine
end GI.Graph.Rooted
