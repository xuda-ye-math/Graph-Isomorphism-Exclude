module

public import GIReduce.Auxiliary.SingleExponential.Refinement.Ground

@[expose] public section

/-!
# Iteration by the sum of coefficient dimensions

Keep the final state in memory. Replaying its local comparison
after the fixed clock expires is the only step that can issue an
instruction to a smaller recursive instance.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Refinement

variable {S D : Type*} {m : S → ℕ}

inductive Change (m : S → ℕ) (D : Type*) (x : S) where
  | finish (d : D)
  | lower (y : S) (lt : m y < m x)

def Change.advance {x : S} : Change m D x → S
  | .finish _ => x
  | .lower y _ => y

abbrev Driver (m : S → ℕ) (D : Type*) := ∀ x, Change m D x

namespace Driver

variable (v : Driver m D)

def tick (x : S) := (v x).advance

def last (x : S) := v.tick^[m x] x

theorem terminates (k : ℕ) (x : S) (h : m x ≤ k) :
    ∃ z, v (v.tick^[k] x) = .finish z := by
  induction k generalizing x with
  | zero =>
    cases e : v x with
    | finish z => exact ⟨z,e⟩
    | lower y hy => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases e : v x with
    | finish z =>
      have eq : v.tick x = x := by rw [tick,e]; rfl
      rw [eq,Function.iterate_fixed eq]
      exact ⟨z,e⟩
    | lower y hy =>
      have eq : v.tick x = y := by rw [tick,e]; rfl
      rw [eq]
      exact ih y (by omega)

def answer (x : S) := (v.terminates (m x) x le_rfl).choose

theorem final (x : S) : v (v.last x) = .finish (v.answer x) :=
  (v.terminates (m x) x le_rfl).choose_spec

end Driver

end GI.Auxiliary.SingleExponential.Refinement
