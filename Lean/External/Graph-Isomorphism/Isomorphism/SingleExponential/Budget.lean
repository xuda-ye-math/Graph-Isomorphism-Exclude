module

public import GIModel.SingleExponential
public import GIModel.Enumeration
public import GIMachine.Execution

@[expose] public section

/-!
# Measuring and normalizing the single-exponential graph price

A fixed lower cutoff contributes only an absolute constant, including
on edgeless inputs. The order base is at least two even at order zero.
-/

namespace GI.SingleExponential

theorem budget_mono {C a b n d m e : ℕ} (hn : n ≤ m) (hd : d ≤ e) :
    SingleExponentialBudget C a b n d ≤ SingleExponentialBudget C a b m e :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left a hd))) (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) b)

theorem budget_cutoff (k : ℕ) {C a b n d δ : ℕ} (h : δ ≤ d) :
    SingleExponentialBudget C a b n (max k δ) ≤
      SingleExponentialBudget (C * 2 ^ (a * k)) a b n d := by
  unfold SingleExponentialBudget
  rw [Nat.mul_assoc C (2 ^ (a * k)), ← Nat.pow_add, ← Nat.mul_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))))

theorem budget_internal {C a b n d δ : ℕ} (h : δ ≤ d) :
    SingleExponentialBudget C a b n (max 5 δ) ≤
      SingleExponentialBudget (C * 2 ^ (a * 5)) a b n d :=
  budget_cutoff 5 h

theorem budget_normalized (C a b n d : ℕ) :
    SingleExponentialBudget C a b n d ≤
      2 ^ (a * d) * (n + 2) ^ (b + Nat.clog 2 C) := by
  have hc : C ≤ (n + 2) ^ Nat.clog 2 C :=
    (Nat.le_pow_clog (by decide : 1 < 2) C).trans (Nat.pow_le_pow_left (by omega) _)
  rw [SingleExponentialBudget, pow_add, ← Nat.mul_assoc,
    Nat.mul_comm _ ((n + 2) ^ Nat.clog 2 C), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

/-- The explicit polynomial increment for the measured-degree controller. -/
theorem budget_cutoff_normalized (k : ℕ) {C a b n d δ : ℕ} (h : δ ≤ d) :
    SingleExponentialBudget C a b n (max k δ) ≤
      2 ^ (a * d) * (n + 2) ^ (b + k * a + Nat.clog 2 C) := by
  apply (budget_cutoff k h).trans
  apply (budget_normalized _ _ _ _ _).trans
  rw [Nat.add_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.add_le_add_left
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add, Nat.mul_comm C, Nat.mul_comm k]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

/-- A one-way comparison of costs, with the same exponents. -/
theorem budget_le_enumeration (C a b n d : ℕ) :
    SingleExponentialBudget C a b n d ≤ EnumerationBudget C a b n d := by
  have hl : 0 < Nat.clog 2 (d + 2) := Nat.clog_pos (by decide) (by omega)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_right d hl))))

/-- A run at the largest row length suffices for every promised degree. -/
theorem iff_actual_rows (p : RAM.Program) (C a b : ℕ) :
    (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (SingleExponentialBudget C a b n d)) ↔
    ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
      Presents r G → Presents s H →
      ∃ ans, Correct G H ans ∧ RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans)
        (SingleExponentialBudget C a b n (actualDegree r s)) := by
  rw [single_exponential_iff_rows]
  constructor
  · intro run n G H r s hr hs
    obtain ⟨hG, hH⟩ := (actualDegree_le_iff hr hs _).mp le_rfl
    exact run n _ G H r s hG hH hr hs
  · intro run n d G H r s hG hH hr hs
    obtain ⟨ans, correct, halts⟩ := run n G H r s hr hs
    exact ⟨ans, correct, halts.mono
      (budget_mono le_rfl ((actualDegree_le_iff hr hs d).mpr ⟨hG, hH⟩))⟩

end GI.SingleExponential

namespace GI

/-- The original program and the degree coefficient are unchanged. -/
theorem UniformSingleExponentialGI.normalized (h : UniformSingleExponentialGI) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d) * (n + 2) ^ b) := by
  obtain ⟨p, C, a, b, _, run⟩ := h
  refine ⟨p, a, b + Nat.clog 2 C, ?_⟩
  intro n d G H input hG hH enc
  obtain ⟨z, correct, halts⟩ := answers_iff.mp (run n d G H input hG hH enc)
  exact answers_iff.mpr ⟨z, correct, halts.mono (SingleExponential.budget_normalized C a b n d)⟩

/-- The earlier time bound holds for this very program. -/
theorem UniformSingleExponentialGI.enumeration (h : UniformSingleExponentialGI) :
    UniformEnumerationGI := by
  obtain ⟨p, C, a, b, pos, run⟩ := h
  refine ⟨p, C, a, b, pos, ?_⟩
  intro n d G H input hG hH enc
  obtain ⟨z, ok, halts⟩ := answers_iff.mp (run n d G H input hG hH enc)
  exact answers_iff.mpr ⟨z, ok, halts.mono (SingleExponential.budget_le_enumeration C a b n d)⟩

theorem UniformSingleExponentialGI.fpt (h : UniformSingleExponentialGI) : UniformFPTGI := by
  obtain ⟨p, a, b, run⟩ := h.normalized
  obtain ⟨effective, positive⟩ := single_exponential_factor a
  exact ⟨p, _, b, effective.to_comp, positive, run⟩

end GI
