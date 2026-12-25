module

public import GIModel.Enumeration
public import GIMachine.Execution

@[expose] public section

/-!
# The enumeration budget on ordered rows

The graph controller pads the measured degree to five. This contributes
the constant factor `2 ^ (a * 15)`, even if both graphs are edgeless.
The order factor absorbs any absolute multiplier since its base is at
least two, including on the empty input.
-/

namespace GI.Enumeration

theorem budget_mono {C a b n d m e : ℕ} (hn : n ≤ m) (hd : d ≤ e) :
    EnumerationBudget C a b n d ≤ EnumerationBudget C a b m e := by
  have he : degreeExponent d ≤ degreeExponent e :=
    Nat.mul_le_mul hd (Nat.clog_mono_right 2 (Nat.add_le_add_right hd 2))
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left a he))) (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) b)

/-- Padding to a fixed cutoff increases the absolute coefficient only. -/
theorem budget_cutoff (k : ℕ) {C a b n d δ : ℕ} (h : δ ≤ d) :
    EnumerationBudget C a b n (max k δ) ≤
      EnumerationBudget (C * 2 ^ (a * degreeExponent k)) a b n d := by
  rcases le_total k δ with hδ | hδ
  · rw [max_eq_right hδ]
    refine (budget_mono le_rfl h).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
  · rw [max_eq_left hδ]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

theorem budget_internal {C a b n d δ : ℕ} (h : δ ≤ d) :
    EnumerationBudget C a b n (max 5 δ) ≤
      EnumerationBudget (C * 2 ^ (a * 15)) a b n d := by
  have h₅ : degreeExponent 5 = 15 := by decide
  simpa only [h₅] using budget_cutoff (C := C) (a := a) (b := b) (n := n) 5 h

theorem budget_normalized (C a b n d : ℕ) :
    EnumerationBudget C a b n d ≤
      2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ (b + Nat.clog 2 C) := by
  have hc : C ≤ (n + 2) ^ Nat.clog 2 C :=
    (Nat.le_pow_clog (by decide : 1 < 2) C).trans (Nat.pow_le_pow_left (by omega) _)
  rw [EnumerationBudget, pow_add, ← Nat.mul_assoc, Nat.mul_comm _ ((n + 2) ^ Nat.clog 2 C),
    ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

/-- A run at the largest row length suffices for every promised degree. -/
theorem iff_actual_rows (p : RAM.Program) (C a b : ℕ) :
    (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (EnumerationBudget C a b n d)) ↔
    ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
      Presents r G → Presents s H →
      ∃ ans, Correct G H ans ∧ RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans)
        (EnumerationBudget C a b n (actualDegree r s)) := by
  rw [enumeration_iff_rows]
  constructor
  · intro run n G H r s hr hs
    obtain ⟨hG, hH⟩ := (actualDegree_le_iff hr hs _).mp le_rfl
    exact run n _ G H r s hG hH hr hs
  · intro run n d G H r s hG hH hr hs
    obtain ⟨ans, correct, halts⟩ := run n G H r s hr hs
    exact ⟨ans, correct, halts.mono
      (budget_mono le_rfl ((actualDegree_le_iff hr hs d).mpr ⟨hG, hH⟩))⟩

end GI.Enumeration

namespace GI

/-- The original program and the degree coefficient are unchanged. -/
theorem UniformEnumerationGI.normalized (h : UniformEnumerationGI) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b) := by
  obtain ⟨p, C, a, b, _, run⟩ := h
  refine ⟨p, a, b + Nat.clog 2 C, ?_⟩
  intro n d G H input hG hH enc
  obtain ⟨z, correct, halts⟩ := answers_iff.mp (run n d G H input hG hH enc)
  exact answers_iff.mpr ⟨z, correct, halts.mono (Enumeration.budget_normalized C a b n d)⟩

end GI
