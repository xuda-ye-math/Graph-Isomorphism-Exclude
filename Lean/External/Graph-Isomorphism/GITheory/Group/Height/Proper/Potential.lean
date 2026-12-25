module

public import GITheory.Group.Height.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The ordinary potential and its two kinds of decrease

Its logarithm uses the integer composition mass. The comparison lemmas
apply to nontrivial children, since trivial groups are omitted from the
maximum. A fractional mass saving can be certified by integer arithmetic.
-/

namespace GI.Height

noncomputable def potential (G : Type) [Group G] [Finite G] : ℝ :=
  (height G : ℝ) + Real.logb 2 (mass G)

namespace potential

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]

theorem congr (e : G ≃* H) : potential G = potential H := by
  rw [potential,potential,height.congr e,mass.congr e]

theorem mono (hg : Nontrivial G) (hh : height G ≤ height H) (hm : mass G ≤ mass H) :
    potential G ≤ potential H := by
  have hp : (0 : ℝ) < mass G := by exact_mod_cast mass.pos G
  exact add_le_add (Nat.cast_le.mpr hh)
    (Real.logb_le_logb_of_le (by norm_num) hp (Nat.cast_le.mpr hm))

theorem unit (hg : Nontrivial G) (hh : height G < height H) (hm : mass G ≤ mass H) :
    potential G ≤ potential H - 1 := by
  have hp : (0 : ℝ) < mass G := by exact_mod_cast mass.pos G
  have ht : (height G : ℝ) + 1 ≤ height H := by exact_mod_cast hh
  have hl := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) hp
    (Nat.cast_le.mpr hm)
  unfold potential
  linarith

theorem log_saving {a : ℕ} (ha : 0 < a) :
    1 / (a : ℝ) ≤ Real.logb 2 (1 + 1 / (a : ℝ)) := by
  have hp : (0 : ℝ) < a := by exact_mod_cast ha
  have h : (2 : ℝ) ≤ (1 + 1 / (a : ℝ)) ^ a := by
    refine le_trans ?_ (one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / a by
      exact le_trans (show (-2 : ℝ) ≤ 0 by norm_num) (by positivity)) a)
    rw [mul_one_div_cancel hp.ne']
    norm_num
  have hl := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by norm_num) h
  rw [Real.logb_self_eq_one (by norm_num),Real.logb_pow,mul_comm] at hl
  exact (div_le_iff₀ hp).mpr hl

theorem ratio (hg : Nontrivial G) (hh : height G ≤ height H) {a : ℕ}
    (ha : 0 < a) (hm : (a+1) * mass G ≤ a * mass H) :
    potential G ≤ potential H - 1 / (a : ℝ) := by
  have hp : (0 : ℝ) < a := by exact_mod_cast ha
  have hv : (0 : ℝ) < mass G := by exact_mod_cast mass.pos G
  have hm' : ((a : ℝ)+1) * mass G ≤ (a : ℝ) * mass H := by exact_mod_cast hm
  have he : (1 + 1 / (a : ℝ)) * mass G ≤ mass H := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [← mul_assoc,mul_add,mul_one,mul_one_div_cancel hp.ne']
    exact hm'
  have hl := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by positivity) he
  rw [Real.logb_mul (by positivity) hv.ne'] at hl
  have ht : (height G : ℝ) ≤ height H := by exact_mod_cast hh
  unfold potential
  linarith [log_saving ha]

theorem fraction (hg : Nontrivial G) (hh : height G ≤ height H)
    (hm : 260 * mass G ≤ 259 * mass H) :
    potential G ≤ potential H - 1 / 512 := by
  have he := ratio hg hh (a := 259) (by decide) hm
  norm_num at he
  linarith

end potential
end GI.Height
