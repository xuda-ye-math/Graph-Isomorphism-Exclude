module

public import GITheory.LogSquared.Dense.Triple

@[expose] public section

/-!
# A common bound for the span of the directions

A conjugacy orbit gives spaces D i of equal dimension s, each with
a functional f i. At a shared vector x detected by f l, all three
spaces lie in D l plus the line through x. Any two distinct spaces
already span this entire sum.
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {s : ℕ}

structure Spread (D : I → Submodule F V) (f : I → V →ₗ[F] F) (s : ℕ) : Prop where
  size : ∀ i, finrank F (D i) = s
  large : 2 * finrank F V < 3*s
  detect : ∀ x : V, x ≠ 0 → ∃ i, f i x ≠ 0
  transfer : ∀ i j x, x ∈ D i → f j x ≠ 0 → ∀ y ∈ D i, f j y = 0 → y ∈ D j

namespace Spread

variable {D : I → Submodule F V} {f : I → V →ₗ[F] F} (h : Spread D f s)

include h

theorem three (i j k : I) :
    ∃ P : Submodule F V, D i ≤ P ∧ D j ≤ P ∧ D k ≤ P ∧ finrank F P ≤ s+1 := by
  obtain ⟨x,hi,hj,hk,hx⟩ := triple _ _ _ (h.size i) (h.size j) (h.size k) h.large
  obtain ⟨l,hl⟩ := h.detect x hx
  have lift : ∀ a, x ∈ D a → D a ≤ D l ⊔ F ∙ x :=
    fun a ha => slice _ _ _ _ ha hl (h.transfer a l x ha hl)
  exact ⟨_,lift i hi,lift j hj,lift k hk,(line_bound (D l) x hx).trans
    (Nat.add_le_add_right (h.size l).le 1)⟩

theorem bound (i : I) : finrank F (⨆ j, D j : Submodule F V) ≤ s+1 := by
  by_cases he : ∀ j, D j ≤ D i
  · exact (Submodule.finrank_mono (iSup_le he)).trans ((h.size i).le.trans (Nat.le_succ s))
  push Not at he
  obtain ⟨j,hj⟩ := he
  have hl : D i < D i ⊔ D j := lt_of_le_not_ge le_sup_left (fun he => hj (le_sup_right.trans he))
  have ht := Submodule.finrank_lt_finrank_of_lt hl
  rw [h.size] at ht
  have e : ∀ k, D k ≤ D i ⊔ D j ∧ finrank F (D i ⊔ D j : Submodule F V) ≤ s+1 := by
    intro k
    obtain ⟨P,hi,hj,hk,hp⟩ := h.three i j k
    have he := Submodule.eq_of_le_of_finrank_le (sup_le hi hj) (hp.trans ht)
    rw [he]
    exact ⟨hk,hp⟩
  exact (Submodule.finrank_mono (iSup_le fun k => (e k).1)).trans (e i).2

end Spread
end GI.LogSquared.Dense
