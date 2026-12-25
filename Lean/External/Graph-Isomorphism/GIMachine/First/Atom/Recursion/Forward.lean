module

public import GIMachine.First.Atom.Recursion.Driver

@[expose] public section

/-!
# Reconstructing a request at a given depth

The cap at the root bounds the request at every depth. Once the rank
hits zero, all remaining steps visit the same terminal job.
-/

namespace GI.RAM.First.Atom.Recursion.Driver

open Formula

variable {J : Type 1} (D : Driver J)

def go (x : J) : ℕ → J
  | 0 => x
  | k+1 => D.next (go x k)

theorem cap_le (x : J) (k : ℕ) : D.cap (D.go x k) ≤ D.cap x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (D.space _).trans ih

theorem rank_le (x : J) (k : ℕ) : D.rank (D.go x k) ≤ D.rank x - k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [go]
    by_cases h : D.rank (D.go x k) = 0
    · rw [D.stable _ h, h]
      exact Nat.zero_le _
    have := D.decrease _ h
    omega

theorem bottom (x : J) : D.response (D.go x (D.rank x)) = [] := by
  have h := D.rank_le x (D.rank x)
  exact D.terminal _ (by omega)

theorem forward {α : Type} {Γ : Context α} (x : α → J) {k : α → ℕ}
    (hx : Word Γ (fun a => D.request (x a))) (hc : Num Γ (fun a => D.cap (x a)))
    (hk : Num Γ k) : Word Γ (fun a => D.request (D.go (x a) (k a))) := by
  let w := fun a i => D.request (D.go (x a) i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  refine Word.iterate (v := w) hx hk ?_ hc
    (fun a i _ => (D.smallIn _).trans (D.cap_le (x a) i))
  exact D.down (Γ := Δ) (fun z => D.go (x z.1) z.2) (Word.input Δ none)

end GI.RAM.First.Atom.Recursion.Driver
