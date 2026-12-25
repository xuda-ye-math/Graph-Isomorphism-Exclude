module

public import GITheory.Group.Semisimple.Affine

@[expose] public section

/-!
# One simple-group inequality for both primitive permutation cases

With a nonabelian minimal normal subgroup T^r, the centralizer acts
freely. The conjugation image costs at most (4·outerMax(T))^r and
the minimum faithful degree satisfies μ(T)^r ≤ n². With an abelian
minimal normal subgroup the linear reduction applies to each factor
through its faithful degree inside the supporting vector space.
-/

namespace GI

universe u

namespace Simple

theorem embeds_minIndex (T : Type*) [Group T] [IsSimpleGroup T] [Finite T] :
    EmbedsSym (minIndex T) T := by
  have hn : {n : ℕ | ∃ K : Subgroup T, K ≠ ⊤ ∧ K.index = n}.Nonempty :=
    ⟨_, ⊥, bot_ne_top, rfl⟩
  obtain ⟨K,hk,he⟩ := Nat.sInf_mem hn
  exact embedsSym_of_index K hk he.le

end Simple

namespace RightAction.Primitive

open Simple

variable {G : Type u} {X : Type*} [Group G] [Finite G] [Finite X]
    {ρ : RightAction G X} (h : ρ.Primitive) (hf : Function.Injective ρ.toPerm)

include h hf

theorem nonabelian_product {M : Subgroup G} [M.Normal] (hm : MinimalNormal M)
    (hna : ¬ IsMulCommutative M) {c : ℕ} (bound : OuterDegree.{u} c) :
    abelianOrder G ≤ (Nat.card X)^(1+2*c) := by
  have := h.nontrivial
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨T,_,_,_,_,ι,_,_,⟨e⟩⟩ := hm.power hna
  have ht := h.normal_transitive hf M hm.nontrivial
  have hfree := free_centralizer hf ht x
  have hc : Nat.card (Subgroup.centralizer (M : Set G)) ≤ Nat.card X :=
    Nat.card_le_card_of_injective (fun g => ρ.act x g.val)
      (fun g k he => Subtype.ext (hfree.unique g.property k.property he))
  have hn := (transitive_product (powerAction ρ e) (power_transitive e ht)
    (power_faithful e hf) x).2
  rw [abelianOrder.kernel (conjugation e),conjugation_kernel,pow_add,pow_one]
  apply Nat.mul_le_mul ((abelianOrder.le _).trans hc)
  apply (conjugation_order e).trans
  apply (Nat.pow_le_pow_left (bound T _ (embeds_minIndex T)) _).trans
  rw [← pow_mul,mul_comm c,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left hn _

theorem abelian_product {c : ℕ} (bound : OuterDegree.{u} c) :
    abelianOrder G ≤ (Nat.card X)^(14+2*c) := by
  have := h.nontrivial
  rcases subsingleton_or_nontrivial G with hs | hn
  · rw [abelianOrder.of_subsingleton]
    exact Nat.one_le_pow _ _ Nat.card_pos
  obtain ⟨M,_,_,hm⟩ := exists_minimalNormal (⊤ : Subgroup G) top_ne_bot
  by_cases ha : IsMulCommutative M
  · exact bound.sectionBound.affine h hf hm.nontrivial
  exact (h.nonabelian_product hf hm ha bound).trans (Nat.pow_le_pow_right Nat.card_pos (by omega))

end RightAction.Primitive
end GI
