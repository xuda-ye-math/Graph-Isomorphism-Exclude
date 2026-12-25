module

public import Isomorphism.LogSquared.LeafRAM.SectionIndices
public import GIReduce.Bound.Ordinary.Elementary.SlotWeight

@[expose] public section

/-! # Charging automorphism groups by the original simple indices -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3600
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay.Root

open GI.Vector.Source GI.Simple

/-- For the double logarithm it suffices to bound a generating tuple
by the square of the minimum permutation degree. -/
theorem automorphism_log (T : Type) [Group T] [Finite T] [IsSimpleGroup T] :
    Real.logb 2 (2 + Real.logb 2 (Nat.card (MulAut T))) ≤
      5 * Real.logb 2 (minIndex T) := by
  have lower : 0 ≤ Real.logb 2 (Nat.card (MulAut T)) :=
    Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr Nat.card_pos)
  have upper : Real.logb 2 (Nat.card (MulAut T)) ≤ (minIndex T : ℝ)^4 := by
    have hw : Nat.clog 2 (Nat.card (MulAut T)) ≤ minIndex T ^ 4 :=
      (le_max_right _ _).trans (width_bound T)
    apply le_trans _ (show (Nat.clog 2 (Nat.card (MulAut T)) : ℝ) ≤ (minIndex T : ℝ)^4 by
      exact_mod_cast hw)
    rw [← Real.natCeil_logb_natCast,Nat.cast_ofNat]
    exact Nat.le_ceil _
  have hi : (2 : ℝ) ≤ minIndex T := by exact_mod_cast (two_le_minIndex (T := T))
  have hh : (2 : ℝ) ≤ (minIndex T : ℝ)^4 :=
    le_trans (by norm_num : (2 : ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) hi 4)
  rw [← show ((5 : ℕ) : ℝ) = 5 by norm_num,← Real.logb_pow]
  apply Real.logb_le_logb_of_le (by norm_num) (by linarith)
  have bound := mul_le_mul_of_nonneg_left hi
    (by positivity : (0 : ℝ) ≤ (minIndex T : ℝ)^4)
  rw [show (5 : ℕ) = 4+1 by decide,pow_succ]
  linarith

theorem source_width (x : Root) (h : GI.CFSG) {H : Type} [Group H] {b : ℕ}
    (S : Origin H x.N.action) (π : H →* Equiv.Perm (Fin b)) (hπ : Function.Injective π) :
    ∑ i : x.chief.activeSlots, Real.logb 2 (2 + Real.logb 2 (Nat.card (MulAut
      (x.chief.movingType i)))) ≤ 5 * ((sourceExponent : ℝ) * Real.logb 2 (b + 2 : ℝ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (x.source_log h S π hπ) (by norm_num : (0 : ℝ) ≤ 5))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => automorphism_log _

end GI.LogSquared.Wide.Wire.LeafPlay.Root
end
