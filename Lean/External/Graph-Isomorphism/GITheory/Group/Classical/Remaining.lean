module

public import GITheory.Group.Classical.Models

@[expose] public section

/-!
# The residual automorphism test after the classical reductions

Exclude the polynomial-size groups, alternating groups, projective
linear and symplectic groups and the groups with paired linear blocks.
The last exclusion covers central quotients of the derived classical
groups in the hyperbolic models.
-/

namespace GI.Simple
universe u

/-- The test does not require a recognition algorithm for the stated
families. Its only output is the numerical bound. -/
def RemainingAut (d b a : ℕ) : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    EmbedsSym d T → d ^ (max 128 b) < Nat.card T → ¬ NaturalAlternating T →
      ¬ ProjectiveLinear.{u,0} T → ¬ ProjectiveSymplectic.{u,0} T →
      ¬ PairedLinear.{u,0} T 4 → Nat.card (MulAut T) ≤ (Scales.mk d).P ^ a

variable {d b a : ℕ}

theorem RemainingAut.large (h : RemainingAut.{u} d b a) :
    LargeSimpleAut.{u} d (max 128 b) (max 17408 a) := by
  intro T _ _ _ _ hd ho ha hp hs
  have hm : 0 < (Scales.mk d).P := by unfold Scales.P; positivity
  by_cases hw : PairedLinear.{u,0} T 4
  · have he : ClassicalGroup.exponent 4 = 17408 := by decide
    exact (hw.small_aut hd).trans (Nat.pow_le_pow_right hm (he.le.trans (le_max_left _ _)))
  exact (h T hd ho ha hp hs hw).trans (Nat.pow_le_pow_right hm (le_max_right _ _))

theorem RemainingAut.aut (h : RemainingAut.{u} d b a) :
    ExceptionalAut.{u} d (max ((max 128 b) ^ 2) (max 64 (max 17408 a))) :=
  h.large.aut

end GI.Simple
