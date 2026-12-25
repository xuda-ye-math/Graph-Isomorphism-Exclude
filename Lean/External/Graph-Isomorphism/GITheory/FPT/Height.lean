module

public import GITheory.FPT.Factors
public import GITheory.FPT.Local
public import GITheory.Group.Height.Outer.Geck.Diagram.Final
public import GITheory.Group.Height.Outer.Order.Exceptional

@[expose] public section

/-!
# The local height estimate from the named classification

All unbounded families reuse the original low-height arguments. The sporadic
models are controlled uniformly by their generators and the fixed order maximum.
-/

namespace GI.CFSG

open GI.Simple GI.Height GI.Height.OuterBudget

theorem Sporadic.low {T : Type} [Group T] [Finite T] (h : Sporadic T) :
    LowAt Scale.floor T := by
  refine ⟨multiplier * (12 * Scale.factor), ?_, Fits.of_log ?_⟩
  · apply le_trans _ (Nat.mul_le_mul_left 256 (le_max_left _ _))
    rw [Scale.floor_eq, ← mul_assoc, ← mul_assoc, mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have hl := Nat.log_mono_right (b := 2) ((outer_card_le_aut T).trans h.aut_order)
  rw [Nat.log_pow (by decide : 1 < 2)] at hl
  exact Nat.mul_le_mul_left _ hl

theorem Factors.outer_estimates (main : Factors) : EstimatesAt Scale.floor := by
  intro T _ _ _ _
  rcases main T with ht | hs
  · apply Low.at_floor
    rcases ht with ha | (hl | hp | hu | ho) | ((hb | hz | hr | hw | he | hd) | ⟨-, hlo⟩)
    · exact Low.of_natural ha
    · exact Low.of_projective hl
    · exact Low.of_symplectic hp
    · exact Low.of_unitary hu
    · exact Low.of_orthogonal ho
    · exact Low.of_small (hb.trans (by omega))
    · exact Low.of_suzuki hz
    · exact Low.of_smallRee hr
    · exact Low.of_largeRee hw
    · exact Low.of_split he
    · exact Low.of_diagram hd
    · exact hlo
  exact hs.low

/-! ## Specialization to the classification in local models -/

theorem outer_estimates (main : CFSG) : EstimatesAt Scale.floor :=
  main.factors.outer_estimates

end GI.CFSG
