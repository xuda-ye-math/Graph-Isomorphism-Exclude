module

public import GIModel.MainStatements

@[expose] public section

/-!
# Uniform graph isomorphism at the enumeration bound

The two graph presentations are the entire machine input. The degree bound
enters only the running time estimate, and can be zero.
-/

namespace GI
namespace Enumeration

/-- The degree exponent is zero at degree zero. -/
def degreeExponent (d : ℕ) : ℕ := d * Nat.clog 2 (d + 2)

/-- One unit of degree-dependent work. -/
def workScale (d : ℕ) : ℕ := 2 ^ degreeExponent d

end Enumeration

def EnumerationBudget (C a b n d : ℕ) : ℕ :=
  C * 2 ^ (a * Enumeration.degreeExponent d) * (n + 2) ^ b

/-- A single program decides isomorphism and returns a witness on every positive instance. -/
def UniformEnumerationGI : Prop :=
  ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (EnumerationBudget C a b n d)

/-- Changing between input words and ordered rows preserves the program and price. -/
theorem enumeration_iff_rows (p : RAM.Program) (C a b : ℕ) :
    (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (EnumerationBudget C a b n d)) ↔
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
      DegreeBound G d → DegreeBound H d → Presents r G → Presents s H →
      ∃ ans, Correct G H ans ∧
        RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans) (EnumerationBudget C a b n d) := by
  constructor
  · intro h n d G H r s hG hH hr hs
    exact answers_iff.mp (h n d G H _ hG hH ⟨r, s, hr, hs, rfl⟩)
  · rintro h n d G H _ hG hH ⟨r, s, hr, hs, rfl⟩
    exact answers_iff.mpr (h n d G H r s hG hH hr hs)

theorem uniform_enumeration_iff_rows :
    UniformEnumerationGI ↔ ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
        DegreeBound G d → DegreeBound H d → Presents r G → Presents s H →
        ∃ ans, Correct G H ans ∧
          RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans) (EnumerationBudget C a b n d) := by
  unfold UniformEnumerationGI
  simp only [enumeration_iff_rows]

end GI
