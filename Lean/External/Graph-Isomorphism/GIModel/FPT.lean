module

public import GIModel.MainStatements
public import Mathlib.Computability.Partrec

@[expose] public section

/-!
# Uniform fixed-parameter graph isomorphism

The program sees the encoded graph pair alone. The coefficient is a total
computable function of the degree bound. The program, the coefficient and
the polynomial exponent precede every graph, order and presentation.
-/

namespace GI

/-- The target includes order zero and a witness on every positive instance. -/
def UniformFPTGI : Prop :=
  ∃ (p : RAM.Program) (f : ℕ → ℕ) (c : ℕ), Computable f ∧ (∀ d, 0 < f d) ∧
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (f d * (n + 2) ^ c)

/-- Changing from input words to rows keeps the same program and bound. -/
theorem fpt_iff_rows (p : RAM.Program) (f : ℕ → ℕ) (c : ℕ) :
    (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (f d * (n + 2) ^ c)) ↔
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
      DegreeBound G d → DegreeBound H d → Presents r G → Presents s H →
      ∃ ans, Correct G H ans ∧
        RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans) (f d * (n + 2) ^ c) := by
  constructor
  · intro h n d G H r s hG hH hr hs
    exact answers_iff.mp (h n d G H _ hG hH ⟨r, s, hr, hs, rfl⟩)
  · rintro h n d G H _ hG hH ⟨r, s, hr, hs, rfl⟩
    exact answers_iff.mpr (h n d G H r s hG hH hr hs)

/-- The full instance quantifiers for the public target, with a canonical output word. -/
theorem uniform_fpt_iff_rows :
    UniformFPTGI ↔ ∃ (p : RAM.Program) (f : ℕ → ℕ) (c : ℕ),
      Computable f ∧ (∀ d, 0 < f d) ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
        DegreeBound G d → DegreeBound H d → Presents r G → Presents s H →
        ∃ ans, Correct G H ans ∧
          RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans) (f d * (n + 2) ^ c) := by
  unfold UniformFPTGI
  simp only [fpt_iff_rows]

namespace FPT

/-- An effective upper envelope. This function is used only in the analysis. -/
def prefixMax (g : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (g 0) (fun i a => max a (g i.succ))

theorem le_prefixMax (g : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) :
    g i ≤ prefixMax g n := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact le_rfl
  | succ n ih =>
    change g i ≤ max (prefixMax g n) (g n.succ)
    rcases Nat.eq_or_lt_of_le h with e | lt
    · exact e ▸ le_max_right _ _
    · exact le_trans (ih (Nat.le_of_lt_succ lt)) (le_max_left _ _)

theorem computable_max : Computable₂ (max : ℕ → ℕ → ℕ) := by
  exact (Primrec.nat_add.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
    Primrec.snd).to_comp.of_eq fun p => Nat.sub_add_eq_max p.1 p.2

theorem computable_prefixMax {g : ℕ → ℕ} (hg : Computable g) :
    Computable (prefixMax g) := by
  have step : Computable₂ (fun (_ : ℕ) (q : ℕ × ℕ) => max q.2 (g q.1.succ)) :=
    (computable_max.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  exact Computable.nat_rec Computable.id (Computable.const (g 0)) step

end FPT

/-- A measured-degree proof requires no monotonicity hypothesis on the coefficient. -/
theorem uniform_fpt_of_internal (p : RAM.Program) (g : ℕ → ℕ) (c : ℕ)
    (hg : Computable g)
    (run : ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
      Presents r G → Presents s H →
      ∃ ans, Correct G H ans ∧ RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans)
        (g (internalDegree r s) * (n + 2) ^ c)) : UniformFPTGI := by
  apply uniform_fpt_iff_rows.mpr
  refine ⟨p, fun d => (FPT.prefixMax g (max 5 d)).succ, c,
    Computable.succ.comp ((FPT.computable_prefixMax hg).comp
      (FPT.computable_max.comp (Computable.const 5) Computable.id)),
    fun _ => Nat.succ_pos _, ?_⟩
  intro n d G H r s hG hH hr hs
  obtain ⟨ans, hcorrect, t, w, halts, output, cost⟩ := run n G H r s hr hs
  refine ⟨ans, hcorrect, t, w, halts, output, le_trans cost (Nat.mul_le_mul_right _ ?_)⟩
  have hle : internalDegree r s ≤ max 5 d :=
    max_le_max le_rfl ((actualDegree_le_iff hr hs d).mpr ⟨hG, hH⟩)
  exact Nat.le_succ_of_le (FPT.le_prefixMax g hle)

end GI
