module

public import GITheory.Abelian.Heavy.Normalizer.Bounds
public import GITheory.Abelian.Heavy.Normalizer.Center
public import GITheory.Abelian.Heavy.Alternative

@[expose] public section

/-!
# The invariant large-factor alternative on a faithful linear image

A failed test costs at most three times the complementary budget.
A successful test has a characteristic perfect subgroup and a
small complementary mass. The actual order of its center also fits
the vector-space budget.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.Height GI.Linear Subgroup

variable {K F V : Type} [Group K] [Finite K] [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Finite V] {σ : K →* (V ≃ₗ[F] V)}
    {c w : ℕ} (bound : Simple.OuterOrder.{0} c)
    (hf : Function.Injective σ) (hi : Irreducible σ) (hw : Nat.card V ≤ 2^w)

theorem budget {D : ℕ} (hd : D ≤ 2^w) (c : ℕ) :
    Nat.log 2 D + (290+4*c)*w ≤ (291+4*c)*w := by
  rw [show 291+4*c = 1+(290+4*c) by omega,add_mul 1,one_mul]
  exact Nat.add_le_add_right ((Nat.log_mono_right hd).trans
    (Nat.log_pow (by decide : 1 < 2) _).le) _

include bound hf hi hw

theorem above (big : 3*((291+4*c)*w) < mass K) :
    ∃ E : Subgroup K, ∃ _ : E.Characteristic, Accept E ∧
      mass (K ⧸ E) + mass (center E) ≤ (291+4*c)*w := by
  obtain ⟨E,hE,ha,hb⟩ := (bounds bound hf hi hw).above Nat.card_pos
    ((Nat.mul_le_mul_left 3 (budget hw c)).trans_lt big)
  exact ⟨E,hE,ha,hb.trans (budget hw c)⟩

theorem rejected (none : ∀ E : Subgroup K, ∀ _ : E.Normal, ¬ Accept E) :
    mass K ≤ 3*((291+4*c)*w) :=
  ((bounds bound hf hi hw).rejected Nat.card_pos none).trans (Nat.mul_le_mul_left 3 (budget hw c))

theorem accepted {E : Subgroup K} [E.Normal] (ha : Accept E) :
    mass (K ⧸ E) + mass (center E) ≤ (291+4*c)*w :=
  ((bounds bound hf hi hw).accepted Nat.card_pos ha).trans (budget hw c)

theorem accepted_bits {E : Subgroup K} [E.Normal] (ha : Accept E) :
    mass (K ⧸ E) + Nat.clog 2 (Nat.card (center E)) ≤ (292+4*c)*w := by
  have hc := Nat.clog_le_of_le_pow ((normal_center hf hi E).trans hw)
  have hu := accepted bound hf hi hw ha
  rw [show 292+4*c = 291+4*c+1 by omega,add_mul,one_mul]
  exact Nat.add_le_add ((Nat.le_add_right _ _).trans hu) hc

theorem alternative :
    (mass K ≤ 3*((291+4*c)*w) ∧ ∀ E : Subgroup K, ∀ _ : E.Normal, ¬ Accept E) ∨
    ∃ E : Subgroup K, ∃ _ : E.Characteristic, Accept E ∧ Nat.card (center E) ≤ Nat.card V ∧
      mass (K ⧸ E) + mass (center E) ≤ (291+4*c)*w := by
  by_cases h : ∀ E : Subgroup K, ∀ _ : E.Normal, ¬ Accept E
  · exact Or.inl ⟨rejected bound hf hi hw h,h⟩
  push Not at h
  obtain ⟨E,_,ha⟩ := h
  exact Or.inr ⟨E,ha.characteristic,ha,normal_center hf hi E,accepted bound hf hi hw ha⟩

end GI.Abelian.Heavy.Normalizer
