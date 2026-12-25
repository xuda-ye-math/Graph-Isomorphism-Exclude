module

public import GITheory.Group.Height.Solvable.Length
public import GITheory.Group.Height.Budget
public import GITheory.Group.Height.Large
public import GITheory.Group.Height.Slack

@[expose] public section

/-!
# Pricing a solvable outer action

The elementary logarithmic generator count gives an upper bound
quadratic in binary volume. The contraction on solvable chief factors
absorbs the square without a small-generation hypothesis.
-/

namespace GI.Height

open Simple

variable {t e m : ℕ}

theorem slack.derived (ht : 2^64 ≤ t) (hm : m ≤ t) (he : e^2 ≤ 256*t) :
    slack m + e ≤ slack (2*t) := by
  have hu := cap.lower_square (show 2^64 ≤ 2*t by omega)
  have hd : 12*e ≤ cap (2*t) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    omega
  have hg : cap t + 2*e ≤ cap (2*t) := by
    apply cap.gap (by omega) (two_mul t)
    rw [show 3*(2*t)*(2*e) = t*(12*e) by ring]
    exact Nat.mul_le_mul_left _ hd
  have hl := cap.mono hm
  unfold slack
  omega

theorem volume.outer (T : Type) [Group T] [Finite T] :
    volume (Outer T) ≤ 4 * volume T ^ 2 :=
  (image _ (QuotientGroup.mk'_surjective (inner T))).trans (aut T)

theorem outer_steps
    (T : Type) [Group T] [Finite T] [Group.IsSolvable (Outer T)]
    (ht : 2^64 ≤ t) (hv : volume T ≤ t) :
    ∃ e, Subgroup.derivedSeries (Outer T) e = ⊥ ∧ e^2 ≤ 256*t :=
  Derived.square _ ht ((volume.outer T).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)))

end GI.Height
