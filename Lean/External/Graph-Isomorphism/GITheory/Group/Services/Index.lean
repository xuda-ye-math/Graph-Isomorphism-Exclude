module

public import GITheory.Group.Services.Exchange
public import GITheory.Group.Beta

@[expose] public section

/-!
# The nonabelian composition product and a solvable subgroup of bounded index

For any chief series, the product of its nonabelian layer orders equals
the nonabelian composition product of every composition chain. This
also proves chain independence and completes the solvable subgroup
bound without fixing a particular refining composition chain.
-/

namespace GI

variable {G H : Type*} [Group G] [Group H]

namespace ChiefSeries

theorem subnormal_map (f : H →* G) (hf : f.range.IsSubnormal)
    (N : Subgroup H) [hn : N.Normal] : (N.map f).IsSubnormal := by
  have h := (hn.isSubnormal.map f.rangeRestrict_surjective).trans' hf
  rwa [Subgroup.map_map, MonoidHom.subtype_comp_rangeRestrict] at h

theorem commutator_map (f : H →* G) (N : Subgroup H) [N.Normal]
    (ha : IsMulCommutative (H ⧸ N)) : ⁅f.range, f.range⁆ ≤ N.map f := by
  have hc : commutator H ≤ N := by
    have ht : IsMulCommutative (⊤ : Subgroup (H ⧸ N)) := inferInstance
    have he := ChiefStep.commutator_le_ker (QuotientGroup.mk' N)
      (P := ⊤) le_top ht
    rwa [QuotientGroup.ker_mk', ← commutator_def] at he
  rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator]
  exact Subgroup.map_mono hc

theorem part_order (c : ChiefSeries G ⊤) (f : H →* G) (hi : Function.Injective f) :
    c.part false f.range * c.part true f.range = Nat.card H := by
  rw [part_mul, inf_top_eq]
  exact Nat.card_range_of_injective hi

theorem part_nonabelian [Finite G] (c : ChiefSeries G ⊤)
    (f : H →* G) (hi : Function.Injective f)
    (N : Subgroup H) [N.Normal] [IsSimpleGroup (H ⧸ N)] (hna : ¬ IsMulCommutative (H ⧸ N)) :
    c.part false f.range = c.part false (N.map f) * Nat.card (H ⧸ N) := by
  have : Finite H := Finite.of_injective f hi
  have he := c.part_order f hi
  have hp : 0 < c.part true f.range := Nat.pos_of_ne_zero fun hz =>
    (Nat.card_pos (α := H)).ne' (he.symm.trans (by rw [hz, mul_zero]))
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [he, c.part_eq_of_simple f N hna, mul_right_comm, part_mul, inf_top_eq,
    Subgroup.card_map_of_injective hi, ← Subgroup.index_eq_card, Subgroup.card_mul_index]

theorem part_range [Finite G] (c : ChiefSeries G ⊤) (d : CompositionChain H)
    (f : H →* G) (hi : Function.Injective f) (hf : f.range.IsSubnormal) :
    c.part false f.range = d.beta := by
  induction d with
  | trivial H =>
    rw [CompositionChain.beta]
    exact Nat.eq_one_of_mul_eq_one_right ((c.part_order f hi).trans Nat.card_unique)
  | @step H _ N _ _ rest ih =>
    have hsn := subnormal_map f hf N
    have hrec : c.part false (N.map f) = rest.beta := by
      have hr : (f.comp N.subtype).range = N.map f := by
        rw [MonoidHom.range_comp, Subgroup.subtype_range]
      rw [← hr]
      exact ih _ (hi.comp N.subtype_injective) (hr.symm ▸ hsn)
    rw [CompositionChain.beta, ← hrec]
    split
    · exact c.part_eq_of_abelian hf (by rw [MonoidHom.range_eq_map]; exact Subgroup.map_mono le_top)
        (commutator_map f N ‹_›)
    · exact c.part_nonabelian f hi N ‹_›

theorem cost_eq_beta [Finite G] (c : ChiefSeries G ⊤) (d : CompositionChain G) :
    c.cost = d.beta := by
  have ht : (MonoidHom.id G).range = ⊤ := MonoidHom.range_eq_top.mpr Function.surjective_id
  have hs : (MonoidHom.id G).range.IsSubnormal := ht.symm ▸ Subgroup.IsSubnormal.top
  have he := c.part_range d (MonoidHom.id G) Function.injective_id hs
  rwa [ht, c.part_top] at he

end ChiefSeries

namespace CompositionChain

variable [Finite G]

theorem beta_independent (c d : CompositionChain G) : c.beta = d.beta := by
  obtain ⟨s⟩ := ChiefSeries.exists_for (⊤ : Subgroup G)
  exact (s.cost_eq_beta c).symm.trans (s.cost_eq_beta d)

theorem exists_solvable (c : CompositionChain G) :
    ∃ D : Subgroup G, Group.IsSolvable D ∧ D.index ≤ c.beta := by
  obtain ⟨s⟩ := ChiefSeries.exists_for (⊤ : Subgroup G)
  rw [← s.cost_eq_beta c]
  exact s.exists_solvable

end CompositionChain

end GI
