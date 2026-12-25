module

public import GIMachine.Graph.Rooted.Formula.Arithmetic

@[expose] public section

/-!
# Replacing a register with the value of a formula

The destination may also be an input. Evaluate the reverse word in the
first scratch register, erase the old destination and transfer the answer.
Only the named inputs and the old destination enter the size bound.
-/

namespace GI.RAM.Formula

theorem Word.assign {α : Type} {Γ : Context α} {f : α → Bits} (h : Word Γ f)
    (r : Γ.Key → ℕ) {dst base : ℕ} (hr : ∀ i, r i < base) (hd : dst < base) :
    ∃ (p : Program) (b : ℕ → ℕ), Poly b ∧ ∀ (s : State) (x : α) (n : ℕ),
      (∀ i, s.reg (r i) = Γ.val i x) → (∀ i, (Γ.val i x).length ≤ n) →
      (s.reg dst).length ≤ n → (∀ j, base ≤ j → s.reg j = []) →
      RunsTo p s (s.set dst (f x)) (b n) := by
  let L : Layout Γ := ⟨r, base, base+1, fun i => (hr i).trans (Nat.lt_succ_self _),
    Nat.lt_succ_self _, fun i => (hr i).ne⟩
  obtain ⟨p, b, hb, run⟩ := h.reverse L
  refine ⟨.seq p (.seq (clear dst) (transfer base dst)), _,
    (((Poly.const 6).mul hb).add ((Poly.const 2).mul Poly.input)).add (Poly.const 4), ?_⟩
  intro s x n read size old free
  have r := run s x n ⟨read, size, fun j hj => free j (Nat.le_of_lt hj)⟩
  change RunsTo p s (s.set base ((f x).reverse ++ s.reg base)) (b n) at r
  rw [free _ le_rfl, List.append_nil] at r
  have le := Driver.register_length r base
  rw [State.set_here, free _ le_rfl, List.length_nil, Nat.zero_add] at le
  have erase := clear_exec (s.set base (f x).reverse) dst (s.reg dst) (s.set_other hd.ne _)
  rw [State.swap_set _ hd.ne'] at erase
  have move := transfer_exec ((s.set dst []).set base (f x).reverse) hd.ne' _ (State.set_here ..)
  rw [State.set_set, State.set_eq _ ((s.set_other hd.ne' []).trans (free _ le_rfl)),
    State.set_other _ hd.ne, State.set_here, List.append_nil, List.reverse_reverse,
    State.set_set] at move
  exact (r.seq (erase.seq move).within).mono (by omega)

def two : Context (Bits × Bits) := ⟨Bool, fun b x => if b then x.2 else x.1⟩

theorem Word.fst : Word two Prod.fst := Word.input two false

theorem Word.snd : Word two Prod.snd := Word.input two true

theorem Word.assign₂ {f : Bits × Bits → Bits} (h : Word two f)
    {dst table base : ℕ} (hd : dst < base) (ht : table < base) :
    ∃ (p : Program) (b : ℕ → ℕ), Poly b ∧ ∀ (s : State) (n : ℕ),
      (s.reg dst).length ≤ n → (s.reg table).length ≤ n →
      (∀ i, base ≤ i → s.reg i = []) →
      RunsTo p s (s.set dst (f (s.reg dst, s.reg table))) (b n) := by
  obtain ⟨p, b, hb, run⟩ := h.assign (fun i : Bool => if i then table else dst)
    (by rintro (_ | _); exact hd; exact ht) hd
  refine ⟨p, b, hb, fun s n h₁ h₂ hf => run s (s.reg dst, s.reg table) n ?_ ?_ h₁ hf⟩
  · rintro (_ | _) <;> rfl
  · rintro (_ | _)
    · exact h₁
    · exact h₂

end GI.RAM.Formula
