module

public import GITheory.Group.Height.Outer.Wilson.Cover.Center
public import GITheory.Group.Wilson.Action.Long.Generate
public import GITheory.Group.Height.Outer.Catalog

@[expose] public section

/-!
# From the Wilson model to all large Ree covers

Above the smallest field, perfectness collapses the intermediate
subgroup, and a trivial center turns the central quotient into an
isomorphism. Over the two-element field the elementary order estimate
for a 26-dimensional representation is sufficient.
-/

namespace GI.Wilson

variable {F T : Type*} [Field F] [CharP F 2] [Finite F] [Group T] {τ : F ≃+* F}

theorem cover_equiv (hτ : Twist τ) (hq : 4 ≤ Nat.card F)
    (hz : Subgroup.center (group τ) = ⊥) {K : Subgroup (Ambient F)}
    (hd : ⁅group τ,group τ⁆ ≤ K) (hk : K ≤ group τ)
    (p : K →* T) (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center K) :
    Nonempty (group τ ≃* T) := by
  rw [perfect hτ hq] at hd
  have he := le_antisymm hk hd
  subst K
  have hi : Function.Injective p := p.ker_eq_bot_iff.mp (eq_bot_iff.mpr (hc.trans hz.le))
  exact ⟨MulEquiv.ofBijective p ⟨hi,hp⟩⟩

end GI.Wilson

namespace GI.Simple.LargeRee

open Wilson Height.OuterBudget

variable {T : Type} [Group T] [Finite T]

set_option exponentiation.threshold 1024 in
theorem low_of_standard (h : LargeRee.{0,0} T)
    (hmain : ∀ (F : Type) [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F},
      letI := Wilson.finite (group τ)
      Twist τ → 4 ≤ Nat.card F → Subgroup.center (group τ) = ⊥ ∧ Low (group τ)) :
    Low T := by
  obtain ⟨m,F,_,_,_,hc,K,hd,hk,p,hp,hz⟩ := h
  rcases field_cases hc with h₂ | hq
  · apply Low.of_small
    have hs := Wilson.order p hp
    rw [h₂] at hs
    exact hs.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 676 ≤ 1024))
  have ht := iterate_twist hc
  let _ := Wilson.finite (group (iterateFrobeniusEquiv F 2 (m+1)))
  obtain ⟨hcenter,hlow⟩ := hmain F ht hq
  obtain ⟨e⟩ := cover_equiv ht hq hcenter hd hk p hp hz
  exact hlow.transport e

end GI.Simple.LargeRee
