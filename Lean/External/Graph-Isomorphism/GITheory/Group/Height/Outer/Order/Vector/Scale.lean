module

public import GITheory.Bound.Cost.Scale
public import GITheory.FPT.Sporadic

@[expose] public section

/-!
# A fixed internal scale for the mixed vector recursion

The recursion uses a fixed coefficient of the squared binary width. Raising
the degree to a constant floor makes that coefficient sufficient for the
exceptional models and all twenty-six fixed presentations. The floor affects the local price by an absolute factor
in the exponent. Alternatively, a single use can be paid by a prefactor.
-/

namespace GI.Scales

def vectorPadBits : ℕ := 65536

noncomputable def vectorPadSeed : Scales := ⟨max (2 ^ vectorPadBits) CFSG.sporadicOrder⟩

noncomputable def vectorPad (s : Scales) : Scales := ⟨max s.d vectorPadSeed.d⟩

noncomputable def vectorPadFactor : ℕ :=
  1 + vectorPadSeed.r ^ 2 + vectorPadSeed.d * loglogUp vectorPadSeed.d

variable (s : Scales)

theorem vectorPad_ge : s.d ≤ s.vectorPad.d := le_max_left _ _

theorem vectorPad_orders : CFSG.sporadicOrder ≤ s.vectorPad.d :=
  (le_max_right _ _).trans (le_max_right s.d vectorPadSeed.d)

theorem vectorPad_bits : vectorPadBits ≤ s.vectorPad.r := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have hf : 2 ^ vectorPadBits ≤ s.vectorPad.d :=
    (le_max_left _ _).trans (le_max_right s.d vectorPadSeed.d)
  exact hf.trans ((Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _))

theorem vectorPad_r : s.r ≤ s.vectorPad.r :=
  Nat.clog_mono_right 2 (Nat.add_le_add_right s.vectorPad_ge 2)

theorem le_vectorPad_P : s.P ≤ s.vectorPad.P :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left s.vectorPad_r _)

theorem vectorPad_cases : s.vectorPad = s ∨ s.vectorPad = vectorPadSeed := by
  rcases le_total s.d vectorPadSeed.d with h|h
  · exact Or.inr (by rw [vectorPad,max_eq_right h])
  · exact Or.inl (by rw [vectorPad,max_eq_left h])

private theorem pad_cost (w : Scales → ℕ) (hd : 5 ≤ s.d)
    (hw : 5 ≤ s.d → 0 < w s) (hk : w vectorPadSeed ≤ vectorPadFactor) :
    w s.vectorPad ≤ w s * vectorPadFactor := by
  rcases s.vectorPad_cases with h|h
  · rw [h]
    exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (Nat.zero_lt_one)
      ((Nat.le_add_right _ (vectorPadSeed.r ^ 2)).trans (Nat.le_add_right _ _)))
  · rw [h]
    exact hk.trans (Nat.le_mul_of_pos_left _ (hw hd))

theorem vectorPad_F (hd : 5 ≤ s.d) : s.vectorPad.F ≤ s.F ^ vectorPadFactor := by
  unfold F
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (s.pad_cost (fun t => t.d * loglogUp t.d) hd
    (fun h => Nat.mul_pos (lt_of_lt_of_le (by decide) h) (loglogUp_pos _))
    (Nat.le_add_left _ _))

theorem vectorPad_P (hd : 5 ≤ s.d) : s.vectorPad.P ≤ s.P ^ vectorPadFactor := by
  unfold P
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (s.pad_cost (fun t => t.r ^ 2) hd
    (fun _ => Nat.pow_pos s.r_pos) ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _)))

theorem vectorPad_exp (hd : 5 ≤ s.d) (b : ℕ) :
    2 ^ (b * s.vectorPad.d) ≤ s.F ^ (b * vectorPadFactor) := by
  rw [Nat.mul_comm b, Nat.pow_mul, Nat.mul_comm b, Nat.pow_mul]
  exact Nat.pow_le_pow_left (s.vectorPad.W_le_F.trans (s.vectorPad_F hd)) _

theorem vectorPad_prefactor (b n : ℕ) :
    2 ^ (b * (n + s.vectorPad.d)) ≤
      2 ^ (b * vectorPadSeed.d) * 2 ^ (b * (n + s.d)) := by
  rw [← Nat.pow_add, ← Nat.mul_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  rcases s.vectorPad_cases with h|h
  · rw [h]
    exact Nat.le_add_left _ _
  · rw [h, Nat.add_comm n]
    exact Nat.add_le_add_left (Nat.le_add_right n _) _

end GI.Scales
