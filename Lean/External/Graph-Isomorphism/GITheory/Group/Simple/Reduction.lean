module

public import GITheory.Group.Simple.BlockAction

@[expose] public section

/-!
# Reduction of short point tests to one primitive case

Induct on the domain size. A proper invariant partition gives a
strictly smaller quotient or a strictly smaller block. At a primitive
leaf only the case of a nonabelian minimal normal subgroup remains,
and the quotient map must kill both it and its centralizer.
-/

namespace GI.RightAction.ShortTest

universe u v w

variable {T : Type w} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]

/-- The primitive input is an actual faithful action. The general
input can have a kernel if the quotient map kills it. -/
theorem reduce_to_primitive
    (base : ∀ {H Y : Type u} [Group H] [Finite H] [Finite Y] (σ : RightAction H Y),
      σ.Primitive → Function.Injective σ.toPerm →
        ∀ q : H →* T, Function.Surjective q → σ.ShortTest q)
    {G : Type v} [Group G] {X : Type u} [Finite X] (ρ : RightAction G X)
    (p : G →* T) (hp : Function.Surjective p) (hk : ρ.toPerm.ker ≤ p.ker) :
    ρ.ShortTest p := by
  rcases primitive_or_partition p hp hk with h | ⟨r, hr, hb, ht⟩
  · apply of_range ρ p hp hk
    exact base _ h.range (by rw [toPerm_ofPerm]; exact ρ.toPerm.range.subtype_injective)
  rcases ((inferInstance : hr.kernel.Normal).map p hp).eq_bot_or_eq_top with hkill | hfull
  · have hsmall := blocks_smaller hb
    have htest := reduce_to_primitive base (ρ.onBlocks r hr) p hp
      ((Subgroup.map_eq_bot_iff _).mp hkill)
    apply lift (MonoidHom.id G) Quotient.out hsmall.le (fun _ => rfl) _ htest
    intro g y hy
    have he := onBlocks_mk hr y.out g
    rw [Quotient.out_eq, hy, Quotient.out_eq] at he
    exact he
  · obtain ⟨i, hi, hi'⟩ := hr.block_quotient p hk hfull
    have hsmall := block_smaller ht i
    have htest := reduce_to_primitive base (hr.onBlock i) _ hi hi'
    exact block (hr.setwise i) (hr.onBlock i) Subtype.val hsmall.le (hr.setwise_of_fix i)
      (fun _ _ h => Subtype.ext h) htest
termination_by Nat.card X

/-- In the primitive case, a normal subgroup with nontrivial image
has injective restriction if it is minimal. An abelian transitive
normal subgroup is regular. The centralizer of any transitive subgroup
is semiregular. These three cases require no classification input. -/
theorem primitive_cases {G X : Type u} [Group G] [Finite G] [Finite X]
    (ρ : RightAction G X) (h : ρ.Primitive) (hf : Function.Injective ρ.toPerm)
    (p : G →* T) (hp : Function.Surjective p)
    (residual : ∀ (M : Subgroup G) [M.Normal], MinimalNormal M → ¬ IsMulCommutative M →
      (ρ.comap M.subtype).Transitive → M ≤ p.ker →
      Subgroup.centralizer (M : Set G) ≤ p.ker → ρ.ShortTest p) : ρ.ShortTest p := by
  have := h.nontrivial
  have : Nontrivial G := hp.nontrivial
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨M, hM, _, hm⟩ := exists_minimalNormal (⊤ : Subgroup G) top_ne_bot
  have ht := h.normal_transitive hf M hm.nontrivial
  rcases hm.simple_restriction p hp with hk | hi
  · by_cases hab : IsMulCommutative M
    · exact regular p hf ht (free_commutative hf ht x)
    by_cases hc : Subgroup.centralizer (M : Set G) ≤ p.ker
    · exact residual M hm hab ht hk hc
    · exact semiregular p (free_centralizer hf ht x) hc
  · exact injective_restriction p hf ht hi.1 x

end GI.RightAction.ShortTest
