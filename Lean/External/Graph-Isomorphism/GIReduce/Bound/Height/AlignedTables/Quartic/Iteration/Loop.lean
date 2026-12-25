module

public import GIReduce.Bound.Height.Routes.Plan

@[expose] public section

/-!
# Bounded descent with adaptive short calls

A failed consistency check may lead to an arbitrary next state. Fuel
bounds every trace independently of its replies. On correct replies
each restart strictly lowers a natural rank, so the fallback is unused.
-/

namespace GI.Faithful.Linked.Iteration

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {State Result : Type}
    (step : State → R.ShortProgram c (Sum Result State)) (fallback : Result)

def loop : ℕ → State → R.ShortProgram c Result
  | 0, _ => .done fallback
  | n + 1, z => (step z).bind fun out =>
    match out with
    | .inl v => .done v
    | .inr u => loop n u

theorem loop_exact (good : State → Prop) (done : Result → Prop) (rank : State → ℕ)
    (sound : ∀ z, good z → ∀ f, ValidShort f (step z) →
      match (step z).run f with
      | .inl v => done v
      | .inr u => good u ∧ rank u < rank z)
    (fuel : ℕ) (z : State) (hz : good z) (hr : rank z < fuel)
    (f : R.ShortAnswers c) (hf : ValidShort f (loop step fallback fuel z)) :
    done ((loop step fallback fuel z).run f) := by
  induction fuel generalizing z with
  | zero => omega
  | succ n ih =>
    unfold ValidShort at hf
    rw [loop,Query.requests_bind] at hf
    have h := sound z hz f (fun y hy => hf y (List.mem_append_left _ hy))
    rw [loop,Query.run_bind]
    cases e : (step z).run f with
    | inl v =>
      rw [e] at h
      exact h
    | inr u =>
      rw [e] at h hf
      exact ih u h.1 (Nat.lt_of_lt_of_le h.2 (Nat.le_of_lt_succ hr))
        (fun y hy => hf y (List.mem_append_right _ hy))

theorem loop_priced {work calls : ℕ}
    (price : ∀ z f, (step z).localCost f ≤ work ∧ ((step z).requests f).length ≤ calls)
    (fuel : ℕ) (z : State) (f : R.ShortAnswers c) :
    (loop step fallback fuel z).localCost f ≤ fuel * work ∧
    ((loop step fallback fuel z).requests f).length ≤ fuel * calls := by
  induction fuel generalizing z with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    rw [loop,Query.localCost_bind,Query.requests_bind,List.length_append,
      Nat.succ_mul,Nat.succ_mul, Nat.add_comm (n * work), Nat.add_comm (n * calls)]
    obtain ⟨hw,hc⟩ := price z f
    cases (step z).run f with
    | inl v => exact ⟨Nat.add_le_add hw (Nat.zero_le _),Nat.add_le_add hc (Nat.zero_le _)⟩
    | inr u => exact ⟨Nat.add_le_add hw (ih u).1,Nat.add_le_add hc (ih u).2⟩

end GI.Faithful.Linked.Iteration
