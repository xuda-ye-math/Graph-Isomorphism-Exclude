module

public import GITheory.Group.Abelian.Order

@[expose] public section

/-!
# Multiplication across exact sequences

Pull a composition chain back from a quotient. At each simple step
the part of the ambient chief series counted as nonabelian changes
by exactly the corresponding composition term. Cancellation gives
the product formula for the abelian part.
-/

namespace GI

variable {G H T : Type*} [Group G] [Group H] [Group T] [Finite G]

namespace ChiefSeries

theorem above_kernel (c : ChiefSeries G ⊤) (d : CompositionChain T)
    (f : H →* G) (hi : Function.Injective f) (hs : f.range.IsSubnormal)
    (p : H →* T) (hp : Function.Surjective p) :
    c.part false f.range = c.part false (p.ker.map f) * d.beta := by
  induction d generalizing H with
  | trivial T =>
    have he : p.ker = ⊤ := top_unique fun _ _ => MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
    rw [he,Subgroup.map_top,CompositionChain.beta,mul_one]
  | @step T _ N hn ht rest ih =>
    let K := N.comap p
    let q := (QuotientGroup.mk' N).comp p
    have hq : Function.Surjective q := (QuotientGroup.mk'_surjective N).comp hp
    have hk : q.ker = K := by
      ext x
      exact QuotientGroup.eq_one_iff (p x)
    have ee : H ⧸ K ≃* T ⧸ N := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective q hq)
    have := ee.isSimpleGroup
    have hr : (f.comp K.subtype).range = K.map f := by
      rw [MonoidHom.range_comp,Subgroup.subtype_range]
    have hsub : (f.comp K.subtype).range.IsSubnormal := by
      rw [hr]
      exact subnormal_map f hs K
    have hker : (p.subgroupComap N).ker.map (f.comp K.subtype) = p.ker.map f := by
      rw [← Subgroup.map_map]
      congr 1
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact congrArg Subtype.val (MonoidHom.mem_ker.mp hy)
      · intro hx
        have hmem : x ∈ K := show p x ∈ N from
          (MonoidHom.mem_ker.mp hx).symm ▸ N.one_mem
        exact ⟨⟨x,hmem⟩,MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hx)),rfl⟩
    have hrec := ih (f.comp K.subtype) (hi.comp K.subtype_injective) hsub _ (p.subgroupComap_surjective N hp)
    rw [hr,hker] at hrec
    rw [CompositionChain.beta]
    split
    · rename_i hab
      have : IsMulCommutative (H ⧸ K) := ee.isMulCommutative.mpr hab
      exact (c.part_eq_of_abelian hs (by rw [MonoidHom.range_eq_map]; exact Subgroup.map_mono le_top)
        (commutator_map f K this)).trans hrec
    · rename_i hna
      have hna' : ¬ IsMulCommutative (H ⧸ K) := fun ha => hna (ee.isMulCommutative.mp ha)
      rw [c.part_nonabelian _ hi K hna',hrec,Nat.card_congr ee.toEquiv,mul_assoc]

end ChiefSeries

namespace abelianOrder

variable [Finite T]

theorem surjection (p : G →* T) (hp : Function.Surjective p) :
    abelianOrder G = abelianOrder p.ker * abelianOrder T := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup G)
  obtain ⟨d⟩ := CompositionChain.exists_for T
  obtain ⟨e⟩ := CompositionChain.exists_for p.ker
  have ht : (MonoidHom.id G).range = ⊤ := MonoidHom.range_eq_top.mpr Function.surjective_id
  have hs : (MonoidHom.id G).range.IsSubnormal := ht.symm ▸ Subgroup.IsSubnormal.top
  have ho := c.above_kernel d (MonoidHom.id G) Function.injective_id hs p hp
  have he := c.part_range e p.ker.subtype p.ker.subtype_injective
    (by rw [Subgroup.subtype_range]; exact p.normal_ker.isSubnormal)
  rw [Subgroup.subtype_range] at he
  rw [ht,Subgroup.map_id,he] at ho
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos e.beta_pos d.beta_pos)
  rw [mul_mul_mul_comm,beta_mul_abelianOrder,beta_mul_abelianOrder,← ho,
    ← c.abelianOrder_eq,c.part_mul,top_inf_eq,Subgroup.card_top,
    Subgroup.card_eq_card_quotient_mul_card_subgroup p.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p hp).toEquiv,mul_comm]

theorem kernel [Finite H] (p : G →* H) :
    abelianOrder G = abelianOrder p.ker * abelianOrder p.range := by
  have h := surjection p.rangeRestrict p.rangeRestrict_surjective
  rwa [MonoidHom.ker_rangeRestrict] at h

theorem quotient (N : Subgroup G) [N.Normal] :
    abelianOrder G = abelianOrder N * abelianOrder (G ⧸ N) := by
  have h := surjection _ (QuotientGroup.mk'_surjective N)
  rwa [QuotientGroup.ker_mk'] at h

end abelianOrder
end GI
