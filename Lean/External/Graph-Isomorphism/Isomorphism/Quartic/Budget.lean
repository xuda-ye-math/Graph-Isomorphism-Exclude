module

public import GIModel.Quartic
public import GIMachine.Execution

@[expose] public section

/-!
# Public degree and price comparisons

The measured degree suffices for each individual program. A separate
comparison transfers an existing guarantee at the smaller price to the
quartic one with the same program and the same leading coefficient.
-/

namespace GI.Quartic

theorem budget_mono {C a b n d m e : ℕ} (hn : n ≤ m) (hd : d ≤ e) :
    QuarticBudget C a b n d ≤ QuarticBudget C a b m e :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))))
    (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) _)

/-- The internal lower bound five costs one constant factor even when the public degree is zero. -/
theorem budget_internal {C a b n d d₀ : ℕ} (h : d₀ ≤ d) :
    QuarticBudget C a b n (max 5 d₀) ≤
      QuarticBudget (C * 2 ^ (a * 5 ^ 4)) a b n d := by
  unfold QuarticBudget
  apply Nat.mul_le_mul_right
  rw [Nat.mul_assoc C, ← Nat.pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  rcases le_total 5 d₀ with hd | hd
  · rw [max_eq_right hd]
    exact (Nat.mul_le_mul_left a (Nat.pow_le_pow_left h 4)).trans (Nat.le_add_left _ _)
  · rw [max_eq_left hd]
    exact Nat.le_add_right _ _

theorem budget_add_constant (C k a b n d : ℕ) :
    QuarticBudget C a b n d + k ≤ QuarticBudget (C + k) a b n d := by
  simp only [QuarticBudget, Nat.add_mul]
  apply Nat.add_le_add_left
  have h₁ : 1 ≤ 2 ^ (a * d ^ 4) := Nat.one_le_pow _ _ (by decide)
  have h₂ : 1 ≤ (n + 2) ^ b := Nat.one_le_pow _ _ (by omega)
  simpa using Nat.mul_le_mul (Nat.mul_le_mul_left k h₁) h₂

/-- One exact-degree check per presentation covers every admissible public degree. -/
theorem iff_actual_rows (p : RAM.Program) (C a b : ℕ) :
    (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (QuarticBudget C a b n d)) ↔
    ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
      Presents r G → Presents s H →
      ∃ ans, Correct G H ans ∧ RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans)
        (QuarticBudget C a b n (actualDegree r s)) := by
  rw [quartic_iff_rows]
  constructor
  · intro run n G H r s hr hs
    obtain ⟨hG, hH⟩ := (actualDegree_le_iff hr hs _).mp le_rfl
    exact run n _ G H r s hG hH hr hs
  · intro run n d G H r s hG hH hr hs
    obtain ⟨ans, correct, halts⟩ := run n G H r s hr hs
    exact ⟨ans, correct, halts.mono
      (budget_mono le_rfl ((actualDegree_le_iff hr hs d).mpr ⟨hG, hH⟩))⟩

/-- For degrees from two onwards, even the coefficient one suffices. -/
theorem loglog_le_cube {d : ℕ} (hd : 2 ≤ d) : loglogUp d ≤ d ^ 3 := by
  have h₁ := Nat.log_le_self 2 (d + 4)
  have h₂ := Nat.log_le_self 2 (1 + Nat.log 2 (d + 4))
  have h₃ : 4 * d ≤ d ^ 3 := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right d (Nat.pow_le_pow_left hd 2)
  unfold loglogUp
  omega

/-- Degree one accounts for the factor two. At degree zero both exponents vanish. -/
theorem degree_le (d : ℕ) : d * loglogUp d ≤ 2 * d ^ 4 := by
  match d with
  | 0 => decide
  | 1 => decide
  | d + 2 =>
    calc
      _ ≤ (d + 2) * (d + 2) ^ 3 := Nat.mul_le_mul_left _ (loglog_le_cube (by omega))
      _ = (d + 2) ^ 4 := Nat.pow_succ'.symm
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

theorem budget_le (C a b n d : ℕ) :
    Budget C a b n d ≤ QuarticBudget C (2 * a) b n d := by
  unfold Budget QuarticBudget
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_assoc a, Nat.mul_comm 2 a, Nat.mul_assoc a]
  exact Nat.mul_le_mul_left _ (degree_le d)

/-- Retain the very same machine, witness, input and output. -/
theorem of_budget {p : RAM.Program} {C a b : ℕ}
    (run : ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (Budget C a b n d)) :
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (QuarticBudget C (2 * a) b n d) := by
  intro n d G H input hG hH enc
  obtain ⟨out, ans, halts, parsed, correct⟩ := run n d G H input hG hH enc
  exact ⟨out, ans, halts.mono (budget_le C a b n d), parsed, correct⟩

end GI.Quartic

namespace GI

theorem uniform_quartic_of_uniform (h : UniformGI) : UniformQuarticGI := by
  obtain ⟨p, C, a, b, hC, run⟩ := h
  exact ⟨p, C, 2 * a, b, hC, Quartic.of_budget run⟩

end GI
