module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# I1. Termination and path length

A strict potential drop of `2⁻¹⁵` pays for one ordinary edge. The extra
unit on R and V nodes permits one conversion R → C. On edges from V
where the first rank stays constant the second rank strictly decreases.
-/

namespace GI.Tasks

inductive Kind
  | ordinary
  | preliminary
  | vector
  deriving DecidableEq, Repr

/-- Labels of nontrivial tasks. Zero-mass terminals are handled by their parent. -/
structure Label where
  kind : Kind
  potential : ℝ
  dimension : ℕ

namespace Label

noncomputable def ticks (x : Label) : ℕ := ⌊2 ^ 15 * x.potential⌋₊

noncomputable def rank (x : Label) : ℕ :=
  2 * x.ticks + if x.kind = .ordinary then 0 else 1

def vectorDim (x : Label) : ℕ := if x.kind = .vector then x.dimension else 0

def counted (x : Label) : ℕ := if x.kind = .vector then 0 else 1

def Drop (y x : Label) : Prop := y.potential + 1 / 2 ^ 15 ≤ x.potential

/-- Local hypotheses from the S and E routines, oriented child first. -/
def Step (y x : Label) : Prop :=
  0 ≤ y.potential ∧
    match x.kind with
    | .ordinary => Drop y x
    | .preliminary => Drop y x ∨ (y.kind = .ordinary ∧ y.potential ≤ x.potential)
    | .vector => y.potential ≤ x.potential ∧ 0 < x.dimension ∧
        (y.kind = .preliminary ∨
          (y.kind = .vector ∧ 0 < y.dimension ∧ 2 * y.dimension ≤ x.dimension))

variable {x y : Label}

theorem ticks_lt (h₀ : 0 ≤ y.potential) (h : Drop y x) : y.ticks < x.ticks := by
  unfold Drop at h
  have hp : 2 ^ 15 * y.potential + 1 ≤ 2 ^ 15 * x.potential := by linarith
  have ht := Nat.floor_mono hp
  rw [Nat.floor_add_one (by positivity)] at ht
  exact ht

theorem ticks_mono (h : y.potential ≤ x.potential) : y.ticks ≤ x.ticks :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem rank_lt_of_drop (h₀ : 0 ≤ y.potential) (h : Drop y x) : y.rank < x.rank := by
  have ht := ticks_lt h₀ h
  unfold rank
  split_ifs <;> omega

theorem step_rank (h : Step y x) : y.rank + x.counted ≤ x.rank := by
  obtain ⟨h₀, h⟩ := h
  cases hk : x.kind with
  | ordinary =>
    simp only [hk] at h
    simpa [counted, hk] using Nat.add_one_le_iff.mpr (rank_lt_of_drop h₀ h)
  | preliminary =>
    simp only [hk] at h
    rcases h with hd | ⟨hy, hle⟩
    · simpa [counted, hk] using Nat.add_one_le_iff.mpr (rank_lt_of_drop h₀ hd)
    · have ht := ticks_mono hle
      simp only [rank, counted, hk, hy, ↓reduceIte, reduceCtorEq]
      omega
  | vector =>
    simp only [hk] at h
    have ht := ticks_mono h.1
    simp only [rank, counted, hk, ↓reduceIte, reduceCtorEq]
    split <;> omega

theorem step_decreases (h : Step y x) :
    Prod.Lex (· < ·) (· < ·) (y.rank, y.vectorDim) (x.rank, x.vectorDim) := by
  have hr := step_rank h
  rcases lt_or_ge y.rank x.rank with hlt | hge
  · exact Prod.Lex.left _ _ hlt
  have he : y.rank = x.rank := by omega
  have hk : x.kind = .vector := by
    unfold counted at hr
    split at hr <;> first | assumption | omega
  rw [he]
  apply Prod.Lex.right
  obtain ⟨_, h⟩ := h
  simp only [hk] at h
  rcases h with ⟨_, hp, hy | ⟨hy, _, hd⟩⟩
  · simpa [vectorDim, hk, hy] using hp
  · simp only [vectorDim, hk, hy, ↓reduceIte]
    omega

/-- Well-foundedness follows from the individual edges, independently of any
assumption that the whole structural tree was constructed beforehand. -/
theorem step_wellFounded : WellFounded Step := by
  have hprod : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  exact (InvImage.wf (fun t : Label => (t.rank, t.vectorDim)) hprod).mono
    (fun _ _ h => step_decreases h)

/-- One level of the generation tree spans an initial edge and zero or more
further edges whose sources are V nodes. -/
inductive Next (x : Label) : Label → Prop where
  | first {y : Label} : Step y x → Next x y
  | through {u y : Label} : Next x u → u.kind = .vector → Step y u → Next x y

theorem next_rank (hx : x.kind ≠ .vector) (h : Next x y) : y.rank < x.rank := by
  induction h with
  | first h =>
    have hr := step_rank h
    simpa [counted, hx, Nat.add_one_le_iff] using hr
  | through _ _ h ih =>
    have hr := step_rank h
    omega

/-- Number of C and R labels along a path, including the final one if present. -/
inductive Path : Label → ℕ → Prop where
  | stop (x : Label) : Path x x.counted
  | extend {x y : Label} {n : ℕ} : Step y x → Path y n → Path x (x.counted + n)

theorem path_bound {n : ℕ} (h : Path x n) : n ≤ x.rank + 1 := by
  induction h with
  | stop x => unfold counted; split <;> omega
  | extend h _ ih =>
    have hr := step_rank h
    omega

/-- The extra one in the logarithm accommodates rounding up the initial
potential. The slack in the constant lets us round down in the conclusion. -/
theorem initial_rank {X : ℕ} (hX : 16 ≤ X)
    (hp : x.potential ≤ 2 ^ 46 * ((Nat.log 2 X : ℝ) + 1)) :
    x.rank + 1 ≤ 2 ^ 63 * Nat.log 2 X := by
  have hl : 4 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hX
  have ht : x.ticks ≤ 2 ^ 61 * (Nat.log 2 X + 1) := by
    apply Nat.floor_le_of_le
    push_cast
    linarith only [hp]
  unfold rank
  split <;> omega

theorem path_log_bound {X n : ℕ} (hX : 16 ≤ X)
    (hp : x.potential ≤ 2 ^ 46 * ((Nat.log 2 X : ℝ) + 1)) (h : Path x n) :
    n ≤ 2 ^ 63 * Nat.log 2 X :=
  le_trans (path_bound h) (initial_rank hX hp)

end Label

end GI.Tasks
