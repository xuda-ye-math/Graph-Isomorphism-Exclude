module

public import GIReduce.LogSquared.Coordinates.Carries

@[expose] public section

/-! # Finite prefixes of the prescribed linear scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Coordinates.Native.Readout
open Matrix Module Multiplicative
open scoped MatrixGroups

namespace Descent

variable {F K V : Type} [Field F] [Field K] [AddCommGroup V] [Module K V]
    {n m j t : ℕ}

abbrev Full (m : ℕ) (F K V : Type) [Field F] [Field K] [AddCommGroup V] [Module K V] :=
  SpecialLinearGroup (Unit ⊕ Ix m) F →* (V ≃ₗ[K] V)

def dropHead (σ : Full (m+1) F K V) : Full m F K V := (Pair.ofFull σ).linear

variable {p : ℕ} [Fact p.Prime] [Fintype F] [Algebra (ZMod p) F] [DecidableEq V]
    (l : Dual (ZMod p) F)

def advance (σ : Full (m+1) F K V) (s : List V) :=
  pass l (ι := Ix m) (Pair.ofFull σ) s

def rounds : (m : ℕ) → Full m F K V → List V → ℕ → List V
  | 0, _, s, _ => s
  | _+1, _, s, 0 => s
  | k+1, σ, s, r+1 => rounds k (dropHead σ) (advance l σ s) r

theorem beginning (σ : Full m F K V) (s : List V) : rounds l m σ s 0 = s := by
  cases m <;> rfl

theorem rounds_length (σ : Full m F K V) (s : List V) (r : ℕ) :
    (rounds l m σ s r).length = s.length := by
  induction m generalizing s r with
  | zero => rfl
  | succ m ih =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [rounds,ih]
      simp only [advance,Natural.pass]
      split <;> simp

theorem finish (σ : Full m F K V) (s : List V) :
    rounds l m σ s m = GI.LogSquared.Classical.Natural.scan l m (Pair.ofFull σ) s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [rounds,ih]
    rfl

end Descent

end GI.LogSquared.Coordinates.Native
end
