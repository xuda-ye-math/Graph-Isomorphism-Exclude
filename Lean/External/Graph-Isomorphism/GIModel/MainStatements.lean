module

public import GIModel.Encoding
public import GIModel.Cost

@[expose] public section

/-!
# The public uniformity and complexity specification

The only run-time input is the encoded graph pair. The analysis supplies
the bound `d` and proves both degree inequalities. The program, its finite
register names and all three numeric constants precede every instance.
The statement includes order zero.
-/

namespace GI

/-- The output parser must succeed. The parsed value may be a negative answer. -/
def Answers {n : ℕ} (p : RAM.Program) (G H : SimpleGraph (Fin n))
    (input : Bits) (limit : ℕ) : Prop :=
  ∃ output ans, RAM.RunsIn p input output limit ∧
    (Codec.answer n).decode output = some ans ∧ Correct G H ans

/-- An exact decision algorithm returning a witness, uniformly over all input presentations. -/
def UniformGI : Prop :=
  ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (Budget C a b n d)

theorem answers_iff {n : ℕ} {p : RAM.Program} {G H : SimpleGraph (Fin n)}
    {input : Bits} {limit : ℕ} :
    Answers p G H input limit ↔
      ∃ ans, Correct G H ans ∧ RAM.RunsIn p input ((Codec.answer n).put ans) limit := by
  constructor
  · rintro ⟨output, ans, run, parsed, correct⟩
    rw [((Codec.answer n).decode_iff).mp parsed] at run
    exact ⟨_, correct, run⟩
  · rintro ⟨ans, correct, run⟩
    exact ⟨_, _, run, (Codec.answer n).decode_put ans, correct⟩

/-- Quantifying over ordered rows and quantifying over valid words give the same claim. -/
theorem uniform_iff_rows :
    UniformGI ↔ ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
        DegreeBound G d → DegreeBound H d → Presents r G → Presents s H →
        ∃ ans, Correct G H ans ∧
          RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans) (Budget C a b n d) := by
  constructor
  · rintro ⟨p, C, a, b, hc, h⟩
    refine ⟨p, C, a, b, hc, ?_⟩
    intro n d G H r s hG hH hr hs
    exact answers_iff.mp (h n d G H _ hG hH ⟨r, s, hr, hs, rfl⟩)
  · rintro ⟨p, C, a, b, hc, h⟩
    refine ⟨p, C, a, b, hc, ?_⟩
    rintro n d G H _ hG hH ⟨r, s, hr, hs, rfl⟩
    exact answers_iff.mpr (h n d G H r s hG hH hr hs)

end GI
