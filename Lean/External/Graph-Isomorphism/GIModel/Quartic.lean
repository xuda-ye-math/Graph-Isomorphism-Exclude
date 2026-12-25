module

public import GIModel.MainStatements

@[expose] public section

/-!
# Uniform graph isomorphism with a quartic degree exponent

The program receives only the encoded graph pair. The public degree bound
controls the price, including when it is zero. All orders and presentations
share one program and three constants.
-/

namespace GI

def QuarticBudget (C a b n d : ℕ) : ℕ :=
  C * 2 ^ (a * d ^ 4) * (n + 2) ^ b

/-- Exact decision and witness production at the quartic price. -/
def UniformQuarticGI : Prop :=
  ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (QuarticBudget C a b n d)

/-- Changing between input words and ordered rows preserves the program and price. -/
theorem quartic_iff_rows (p : RAM.Program) (C a b : ℕ) :
    (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (QuarticBudget C a b n d)) ↔
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
      DegreeBound G d → DegreeBound H d → Presents r G → Presents s H →
      ∃ ans, Correct G H ans ∧
        RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans) (QuarticBudget C a b n d) := by
  constructor
  · intro h n d G H r s hG hH hr hs
    exact answers_iff.mp (h n d G H _ hG hH ⟨r, s, hr, hs, rfl⟩)
  · rintro h n d G H _ hG hH ⟨r, s, hr, hs, rfl⟩
    exact answers_iff.mpr (h n d G H r s hG hH hr hs)

theorem uniform_quartic_iff_rows :
    UniformQuarticGI ↔ ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
        DegreeBound G d → DegreeBound H d → Presents r G → Presents s H →
        ∃ ans, Correct G H ans ∧
          RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans) (QuarticBudget C a b n d) := by
  unfold UniformQuarticGI
  simp only [quartic_iff_rows]

end GI
