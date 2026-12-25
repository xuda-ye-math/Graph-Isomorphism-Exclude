module

public import GITheory.LogSquared.Polar.Orbit

@[expose] public section

/-!
# A triangular bound for the order of the pointwise fixer

Each new independent vector leaves one fewer free coordinate in the
next orbit label. The argument also applies to degenerate fixed spaces.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Module GI.Simple.OuterOrder
variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V)

variable {ρ} {S : Subgroup G} {U : Submodule F V}

theorem grow (hs : Fixes ρ S U) (x : V) :
    Fixes ρ (point ρ x ⊓ S) (U ⊔ F ∙ x) := by
  intro g hg y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_add,map_smul,hs _ hg.2 u hu,show ρ g x = x from hg.1]

theorem trivial (hr : Function.Injective ρ) (hs : Fixes ρ S ⊤) : S = ⊥ := by
  apply bot_unique
  intro g hg
  rw [Subgroup.mem_bot]
  apply hr
  rw [map_one]
  exact LinearEquiv.ext fun x => hs _ hg _ Submodule.mem_top

variable [Finite F] [FiniteDimensional F V]
    (P : Pairing ρ) (hr : Function.Injective ρ)

include P hr in
theorem upper (k : ℕ) (hs : Fixes ρ S U) (hk : finrank F V - finrank F U ≤ k) :
    Nat.card S ≤ Nat.card F^((k+1).choose 2) := by
  induction k generalizing S U with
  | zero =>
    have ht : U = ⊤ := by
      by_contra hn
      have := Submodule.finrank_lt hn
      omega
    subst U
    rw [trivial hr hs,Subgroup.card_bot]
    exact Nat.one_le_pow _ _ Nat.card_pos
  | succ k ih =>
    by_cases ht : U = ⊤
    · subst U
      rw [trivial hr hs,Subgroup.card_bot]
      exact Nat.one_le_pow _ _ Nat.card_pos
    obtain ⟨x,hx⟩ := U.exists_of_finrank_lt (Submodule.finrank_lt ht)
    have hn : x ∉ U := by simpa using hx 1 one_ne_zero
    have hl : U < U ⊔ F ∙ x := lt_of_le_not_ge le_sup_left
      (fun he => hn ((Submodule.span_singleton_le_iff_mem _ _).mp (le_sup_right.trans he)))
    have hd := Submodule.finrank_lt_finrank_of_lt hl
    have h₁ := orbit P hs x
    have h₂ := ih (grow hs x) (by omega)
    rw [← Subgroup.relIndex_mul_card (point ρ x) S,Nat.choose_succ_succ,Nat.choose_one_right,pow_add]
    exact Nat.mul_le_mul (h₁.trans (Nat.pow_le_pow_right Nat.card_pos hk)) h₂

include P hr in
theorem order : Nat.card G ≤ Nat.card F^((finrank F V + 1).choose 2) := by
  rw [← Subgroup.card_top]
  apply upper P hr _ (U := ⊥) _ (Nat.sub_le _ _)
  intro g _ x hx
  rw [show x = 0 from hx,map_zero]

end GI.LogSquared.Polar
