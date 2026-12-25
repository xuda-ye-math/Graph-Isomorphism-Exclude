module

public import GITheory.Group.Symplectic.Projective

@[expose] public section

/-!
# Removing symplectic and polynomial-order groups from the test

A group of order polynomial in the permutation degree has sufficiently
few automorphisms by the elementary logarithmic generator bound. The
symplectic case uses four generators and the extension-plane estimate.
-/

namespace GI.Simple

universe u

/-- Only groups exceeding an arbitrary fixed polynomial in their
permutation degree need an additional automorphism bound here. -/
def LargeSimpleAut (d b a : ℕ) : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    EmbedsSym d T → d ^ b < Nat.card T → ¬ NaturalAlternating T →
      ¬ ProjectiveLinear.{u,0} T → ¬ ProjectiveSymplectic.{u,0} T →
        Nat.card (MulAut T) ≤ (Scales.mk d).P ^ a

variable {d b a : ℕ}

theorem aut_polynomial {T : Type*} [Group T] [Finite T]
    (h : Nat.card T ≤ d ^ b) : Nat.card (MulAut T) ≤ (Scales.mk d).P ^ (b ^ 2) := by
  have hl : d ≤ 2 ^ (Scales.mk d).r :=
    (Nat.le_add_right d 2).trans (Nat.le_pow_clog (by decide) (d+2))
  have he := h.trans (Nat.pow_le_pow_left hl b)
  rw [← pow_mul] at he
  rw [Scales.P,← pow_mul,← mul_pow]
  exact aut_square he

theorem LargeSimpleAut.aut (h : LargeSimpleAut.{u} d b a) :
    ExceptionalAut.{u} d (max (b ^ 2) (max 64 a)) := by
  intro T _ _ _ _ hd ha hp
  have hm : 0 < (Scales.mk d).P := by unfold Scales.P; positivity
  by_cases hs : ProjectiveSymplectic.{u,0} T
  · exact (hs.small_aut hd).trans
      (Nat.pow_le_pow_right hm ((le_max_left 64 a).trans (le_max_right _ _)))
  rcases le_or_gt (Nat.card T) (d ^ b) with ho|ho
  · exact (aut_polynomial ho).trans (Nat.pow_le_pow_right hm (le_max_left _ _))
  exact (h T hd ho ha hp hs).trans
    (Nat.pow_le_pow_right hm ((le_max_right 64 a).trans (le_max_right _ _)))

end GI.Simple
