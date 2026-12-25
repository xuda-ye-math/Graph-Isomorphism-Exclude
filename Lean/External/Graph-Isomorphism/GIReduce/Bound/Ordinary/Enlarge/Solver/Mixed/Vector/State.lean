module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Abelian.Preliminary.Profile.State
public import GITheory.Group.Height.Section.Closure

@[expose] public section

/-!
# Homogeneous vector size profiles

The mass refers to a single simple constituent, independent
of its multiplicity. The full underlying permutation cover is
tracked separately from the width of the supporting local part.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Mixed.Vector

open GI.Tasks GI.Height GI.Bound GI.Simple GI.Abelian.Preliminary

variable {K J : Type} [Group K] [Finite K] [Group J] [Finite J]
    {P Q : Type} [Finite P] [Finite Q] {p u b w n t d A : ℕ}

def bits (p u : ℕ) := u * Nat.clog 2 p

def state (K : Type) [Group K] [Finite K] (P : Type) [Finite P]
    (p u w n t : ℕ) : State where
  label := ⟨.vector,potential K,u⟩
  mass := bits p u
  width := w
  cover := n
  topDomain := t
  topLog := Nat.clog 2 (Nat.card P)
  localLog := Nat.clog 2 (Nat.card K)

theorem bits_large (hp : 1 < p) (u : ℕ) : u ≤ bits p u := by
  apply Nat.le_mul_of_pos_right
  by_contra! he
  have h := Nat.le_pow_clog (by decide : 1 < 2) p
  rw [Nat.eq_zero_of_le_zero he,pow_zero] at h
  exact hp.not_ge h

theorem bits_scaled {v : ℕ} (h : b*v ≤ u) (p : ℕ) : b * bits p v ≤ bits p u := by
  rw [bits,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem nonnegative (K : Type) [Group K] [Finite K] : 0 ≤ potential K := by
  rcases subsingleton_or_nontrivial K with _ | hn
  · simp [potential,mass.zero]
  have hm : (1:ℝ) ≤ mass K := by exact_mod_cast mass.pos K
  exact add_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hm)

variable (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

include models estimates in
theorem section_potential (h : IsSection K J) : potential J ≤ potential K := by
  rcases subsingleton_or_nontrivial J with hs | hn
  · simpa only [potential,(height.zero _).mpr hs,mass.zero,Nat.cast_zero,Real.logb_zero,
      zero_add] using nonnegative K
  exact potential.mono hn (height.section_of_estimates models estimates h) (mass.of_section h)

theorem section_log (h : IsSection K J) :
    Nat.clog 2 (Nat.card J) ≤ Nat.clog 2 (Nat.card K) :=
  Nat.clog_mono_right _ (card_section h)

end GI.Faithful.Ordinary.Frame.Mixed.Vector
