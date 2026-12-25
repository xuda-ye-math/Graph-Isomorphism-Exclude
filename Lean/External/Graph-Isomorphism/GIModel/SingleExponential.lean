module

public import GIModel.FPT

@[expose] public section

/-!
# Uniform graph isomorphism in single-exponential time

The input consists of two graph presentations. Neither the promised
bound nor the measured degree is an extra input to the program.
The exponential factor is exactly one when the degree is zero.
-/

namespace GI

def SingleExponentialBudget (C a b n d : ℕ) : ℕ :=
  C * 2 ^ (a * d) * (n + 2) ^ b

def UniformSingleExponentialGI : Prop :=
  ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (SingleExponentialBudget C a b n d)

/-- The coefficient is an effective function for each fixed exponent. -/
theorem single_exponential_factor (a : ℕ) :
    Primrec (fun d : ℕ => (2 : ℕ) ^ (a * d)) ∧
      ∀ d : ℕ, 0 < (2 : ℕ) ^ (a * d) := by
  have power : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact ⟨power.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const a) Primrec.id),
    fun _ => Nat.pow_pos (by decide)⟩

theorem single_exponential_iff_rows (p : RAM.Program) (C a b : ℕ) :
    (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (SingleExponentialBudget C a b n d)) ↔
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
      DegreeBound G d → DegreeBound H d → Presents r G → Presents s H →
      ∃ ans, Correct G H ans ∧
        RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans)
          (SingleExponentialBudget C a b n d) :=
  fpt_iff_rows p (fun d => C * 2 ^ (a * d)) b

theorem uniform_single_exponential_iff_rows :
    UniformSingleExponentialGI ↔ ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
        DegreeBound G d → DegreeBound H d → Presents r G → Presents s H →
        ∃ ans, Correct G H ans ∧
          RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans)
            (SingleExponentialBudget C a b n d) := by
  unfold UniformSingleExponentialGI
  simp only [single_exponential_iff_rows]

end GI
