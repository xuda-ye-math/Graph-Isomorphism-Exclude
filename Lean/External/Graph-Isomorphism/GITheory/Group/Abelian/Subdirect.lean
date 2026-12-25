module

public import GITheory.Group.Abelian.Extension

@[expose] public section

/-!
# Subdirect products and special cases for the abelian factor product

Pass to one projection and restrict the remaining maps to its kernel.
Their images are normal in the original projections. The product
bound therefore requires no subgroup monotonicity assertion.
-/

namespace GI.abelianOrder

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

theorem of_solvable (G : Type*) [Group G] [Finite G] [hg : Group.IsSolvable G] :
    abelianOrder G = Nat.card G := by
  obtain ⟨d⟩ := CompositionChain.exists_for G
  have hb : d.beta = 1 := by
    revert hg
    induction d with
    | trivial => intro; rfl
    | @step T _ N _ _ r ih =>
      intro hT
      have : Group.IsSolvable (T ⧸ N) :=
        Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective N)
      have ha : IsMulCommutative (T ⧸ N) := by
        by_contra hn
        have := Simple.perfect_of_nonabelian hn
        exact Group.IsPerfect.not_isSolvable _ ‹Group.IsSolvable (T ⧸ N)›
      rw [CompositionChain.beta,ite_eq_left ha]
      exact ih
  simpa only [hb,one_mul] using beta_mul_abelianOrder d

theorem of_simple (G : Type*) [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ IsMulCommutative G) : abelianOrder G = 1 := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup G)
  have hbot : IsSimpleGroup (G ⧸ (⊥ : Subgroup G)) := QuotientGroup.quotientBot.isSimpleGroup
  have hna' : ¬ IsMulCommutative (G ⧸ (⊥ : Subgroup G)) :=
    fun ha => hna (QuotientGroup.quotientBot.isMulCommutative.mp ha)
  have he := c.part_eq_of_simple (MonoidHom.id G) ⊥ hna'
  rw [MonoidHom.range_eq_top.mpr Function.surjective_id,c.abelianOrder_eq,Subgroup.map_bot] at he
  have ht := c.part_mul ⊥
  rw [bot_inf_eq,Subgroup.card_bot] at ht
  exact he.trans (Nat.eq_one_of_mul_eq_one_left ht)

omit [Finite G] in
theorem image_normal (K : Subgroup G) [hn : K.Normal] (p : G →* H) :
    abelianOrder (p.comp K.subtype).range ≤ abelianOrder p.range := by
  let J := K.map p.rangeRestrict
  have : J.Normal := hn.map _ p.rangeRestrict_surjective
  have he : J.map p.range.subtype = (p.comp K.subtype).range := by
    rw [show J = _ from rfl,Subgroup.map_map,p.subtype_comp_rangeRestrict,
      MonoidHom.range_comp,Subgroup.subtype_range]
  rw [← he,← congr (J.equivMapOfInjective _ p.range.subtype_injective)]
  exact normal J

theorem of_injective (p : G →* H) (hi : Function.Injective p) :
    abelianOrder G = abelianOrder p.range :=
  congr (MulEquiv.ofBijective p.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h),p.rangeRestrict_surjective⟩)

theorem subdirect {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (s : Finset ι) (f : ∀ i, G →* A i) (hsep : ∀ g, (∀ i ∈ s, f i g = 1) → g = 1) :
    abelianOrder G ≤ ∏ i ∈ s, abelianOrder (f i).range := by
  classical
  induction s using Finset.induction_on generalizing G with
  | empty =>
    have : Subsingleton G := ⟨fun g h => (hsep g (by simp)).trans (hsep h (by simp)).symm⟩
    rw [of_subsingleton,Finset.prod_empty]
  | @insert i s hi ih =>
    let K := (f i).ker
    have hrec : abelianOrder K ≤ ∏ j ∈ s, abelianOrder ((f j).comp K.subtype).range := by
      apply ih (fun j => (f j).comp K.subtype)
      intro g hg
      apply Subtype.ext
      apply hsep
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact g.property
      · exact hg j hj'
    rw [Finset.prod_insert hi,kernel (f i),mul_comm]
    exact Nat.mul_le_mul_left _ (hrec.trans (Finset.prod_le_prod (fun j _ => image_normal K (f j))))

end GI.abelianOrder
