module

public import GITheory.Group.LinearRoot.Count
public import GITheory.Group.LinearRoot.Extension

@[expose] public section

/-!
# Outer orders of all finite projective special linear groups

The estimate here uses neither a classification theorem nor the
description of the full automorphism group. Above dimension two the
automorphism count and the degree estimate absorb each other linearly
in the dimension. The same exponent covers dimension two separately.
-/

namespace GI

open scoped MatrixGroups

universe u v

variable {T : Type*} [Group T] [Finite T] [Nontrivial T]

theorem LinearRoot.outer {F : Type*} [Field F] [Finite F] {n d : ℕ}
    (h : EmbedsSym d T) (w : PSL(n+2,F) ≃* T) :
    Nat.card (Simple.Outer T) ≤ d^24 := by
  by_cases hn : n = 0
  · subst n
    exact rank_two_outer h w
  have hd : EmbedsSym d PSL(n+2,F) := by
    obtain ⟨f,hf⟩ := h
    exact ⟨f.comp w.toMonoidHom,hf.comp w.injective⟩
  rw [← Nat.card_congr (Simple.outerCongr w).toEquiv]
  refine (outer_count (by omega)).trans ?_
  have hw : (n+2)*2*4 ≤ n*24 := by omega
  refine (Nat.pow_le_pow_right Nat.card_pos hw).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (degree hd) _

namespace Simple

/-- The dimension and field need not be recovered from the action. -/
def ProjectiveLinear (T : Type u) [Group T] : Prop :=
  ∃ (n : ℕ) (F : Type v) (_ : Field F) (_ : Finite F), Nonempty (PSL(n+2,F) ≃* T)

theorem ProjectiveLinear.outer {d : ℕ} (h : ProjectiveLinear.{_,v} T) (hd : EmbedsSym d T) :
    Nat.card (Outer T) ≤ d^24 := by
  obtain ⟨n,F,_,_,⟨w⟩⟩ := h
  exact LinearRoot.outer hd w

theorem OuterDegree.of_non_linear {k a : ℕ}
    (h : ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
      ¬ NaturalAlternating T → ¬ ProjectiveLinear.{u,v} T → 2^k < Nat.card T →
      ∀ d, EmbedsSym d T → ∀ L : Subgroup (Outer T), Group.IsSolvable L → Nat.card L ≤ d^a) :
    OuterDegree.{u} (2 + max 1 (max (k^2) (max 24 a))) := by
  apply OuterDegree.of_remaining
  intro T _ _ _ _ ha hk d hd L hl
  have hp : 0 < d := lt_of_lt_of_le (by decide) hd.two_le
  by_cases hw : ProjectiveLinear.{u,v} T
  · exact L.card_le_card_group.trans ((hw.outer hd).trans (Nat.pow_le_pow_right hp (le_max_left _ _)))
  exact (h T ha hw hk d hd L hl).trans (Nat.pow_le_pow_right hp (le_max_right _ _))

end Simple
end GI
