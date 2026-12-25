module

public import GIMachine.Quartic.Solvable.Stack.Step

@[expose] public section

/-!
# Iterating the stack controller with a polynomial charge

The root rank bounds the number of transitions. A runner may
also use any larger computable bound, since the completed state
does not change. Neither the ranks nor the room bounds of the
descendants need to be computed.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Stack.Runs

open Formula Labels Machine

variable {J : Type 1} {D : Spec J} {α : Type} {Γ : Context α}

theorem compute_le (r : Runs D) (x : α → J)
    (hx : Word Γ (fun a => D.input (x a))) {n b : α → ℕ}
    (hn : Num Γ n) (hb : Num Γ b)
    (time : ∀ a, D.rank (x a) ≤ n a) (space : ∀ a, D.room (x a) ≤ b a) :
    Word Γ (fun a => D.output (x a)) := by
  let v := fun a i => (Machine.run D (x a) i).word
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have first : Word Γ (fun a => v a 0) :=
    (Word.bit Γ true).append (writePair hx (Word.const Γ []))
  have next : Word Δ (fun z => v z.1 (z.2+1)) :=
    r.step (Γ := Δ) (fun z => Machine.run D (x z.1) z.2) (Word.input Δ none)
      (fun z => valid_run D (x z.1) z.2)
  have one := Num.const Γ 1
  have cap : Num Γ (fun a => budget (n a) (b a)) :=
    ((((Num.const Γ 2).mul hb).add one).mul (hn.add one)).add one
  have small : ∀ a i, i ≤ n a → (v a i).length ≤ budget (n a) (b a) := by
    intro a i _
    refine (run_length D (x a) i).trans ?_
    exact Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (space a)) _)
      (Nat.add_le_add_right (time a) _)) _
  have result := Word.iterate (v := v) first hn next cap small
  apply (Machine.split (fun a => Machine.run D (x a) (n a)) result).1.congr
  intro a
  let m := Machine.run D (x a) (n a)
  have zero : m.cost = 0 :=
    Nat.eq_zero_of_le_zero ((run_cost D (x a) _).trans_eq (Nat.sub_eq_zero_of_le (time a)))
  obtain ⟨mode,empty⟩ := finished zero
  have h : linked D (D.room (x a)) (D.output (x a)) m.stack (D.output m.current) :=
    (valid_run D (x a) (n a)).2
  rw [empty,linked] at h
  change m.data = _
  simp [data,mode,h]

theorem compute (r : Runs D) (x : α → J)
    (hx : Word Γ (fun a => D.input (x a)))
    (hn : Num Γ (fun a => D.rank (x a))) (hr : Num Γ (fun a => D.room (x a))) :
    Word Γ (fun a => D.output (x a)) :=
  r.compute_le x hx hn hr (fun _ => le_refl _) (fun _ => le_refl _)

end GI.RAM.First.Quartic.Inflation.Solvable.Stack.Runs

