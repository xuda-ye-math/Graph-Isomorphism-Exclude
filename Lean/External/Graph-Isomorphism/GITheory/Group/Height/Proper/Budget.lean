module

public import GITheory.Group.Height.Proper.Scaled

@[expose] public section

/-!
# Retaining the structural decrement with a larger row coefficient

Four applications of a short Bernoulli estimate suffice. A row coefficient
of 20,480 still yields the same decrement 2⁻¹⁵ used by the task rank.
-/

namespace GI.Height.Proper

open Simple

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem cheap_first_of_estimates (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor) (ht : TypeI T ∨ ¬ 5 ≤ letters T) : Cheap T := by
  by_cases hi : TypeI T
  · exact cheap_typeI hi
  exact fun U _ => proper_nonalt_of_estimates main estimates (ht.resolve_left hi) hi U

theorem log_budget : 1 / (2 : ℝ)^15 ≤ Real.logb 2 (1 + 1 / 40960) := by
  let a : ℝ := 1 + 1 / 40960
  have hh : (6 : ℝ) / 5 ≤ a^8192 := by
    exact le_trans (by norm_num : (6 : ℝ) / 5 ≤ 1 + ((8192 : ℕ) : ℝ) * (1 / 40960))
      (one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 40960 by norm_num) 8192)
  have he : 2 ≤ a ^ (8192*4) := by
    rw [pow_mul]
    exact le_trans (by norm_num : (2 : ℝ) ≤ (6 / 5) ^ 4)
      (pow_le_pow_left₀ (by norm_num) hh _)
  have hl := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by norm_num) he
  rw [Real.logb_self_eq_one (by norm_num),Real.logb_pow] at hl
  change 1 / (2 : ℝ)^15 ≤ Real.logb 2 a
  rw [div_le_iff₀ (by norm_num),mul_comm]
  exact le_trans hl (by norm_num)

theorem fraction_budget {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    (hg : Nontrivial G) (hh : height G ≤ height H)
    (hm : 40961 * mass G ≤ 40960 * mass H) :
    potential G ≤ potential H - 1 / 2^15 := by
  have hv : (0 : ℝ) < mass G := by exact_mod_cast mass.pos G
  have hm' : (40961 : ℝ) * mass G ≤ 40960 * mass H := by exact_mod_cast hm
  have he : (1 + 1 / 40960 : ℝ) * mass G ≤ mass H := by linarith
  have hl := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by positivity) he
  rw [Real.logb_mul (by norm_num) hv.ne'] at hl
  have ht : (height G : ℝ) ≤ height H := by exact_mod_cast hh
  unfold potential
  linarith [log_budget]

namespace Row

variable {P I H : Type} [Group P] [Finite P] [Group H] [Finite H]
    [Finite I] {A F : Subgroup P} [F.Normal] {j : ℕ} {p : I → F →* T} (r : Row p)

include r

theorem proper_budget (h : A ⊔ F = ⊤) (ha : A ≠ ⊤) (hnt : Nontrivial A)
    (small : Cheap T) (hu : At j (P ⧸ F)) (ht : ∀ i, Paid (j+1) (p i))
    (hsize : mass P ≤ 20480 * mass F) (hj : j+1 ≤ height H) (hm : mass P ≤ mass H) :
    potential A ≤ potential H - 1 / 2^15 := by
  rcases r.dichotomy h ha small hu ht with hh|⟨hh,hs⟩
  · have hp := potential.unit hnt (show height A < height H by omega)
      ((mass.mono A).trans hm)
    linarith
  exact fraction_budget hnt (hh.trans hj) (by omega)

end Row
end GI.Height.Proper
