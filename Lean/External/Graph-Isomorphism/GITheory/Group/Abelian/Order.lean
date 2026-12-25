module

public import GITheory.Group.Services.Index

@[expose] public section

/-!
# Intrinsic product of the abelian composition factor orders

The product can be read from any chief series or any composition
series. Its restriction to a subnormal subgroup agrees with the
product of the subgroup's own abelian factors. In particular it is
monotone for subnormal inclusions.
-/

noncomputable section

namespace GI

def abelianOrder (G : Type*) [Group G] [Finite G] : ℕ :=
  (Classical.choice (ChiefSeries.exists_for (⊤ : Subgroup G))).part true ⊤

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

theorem ChiefSeries.order_split (c : ChiefSeries G ⊤) (d : CompositionChain G) :
    d.beta * c.part true ⊤ = Nat.card G := by
  rw [← c.cost_eq_beta d,← c.part_top,c.part_mul,top_inf_eq,Subgroup.card_top]

theorem beta_mul_abelianOrder (d : CompositionChain G) : d.beta * abelianOrder G = Nat.card G :=
  ChiefSeries.order_split _ d

theorem ChiefSeries.abelianOrder_eq (c : ChiefSeries G ⊤) : c.part true ⊤ = abelianOrder G := by
  obtain ⟨d⟩ := CompositionChain.exists_for G
  exact Nat.eq_of_mul_eq_mul_left d.beta_pos
    ((c.order_split d).trans (beta_mul_abelianOrder d).symm)

namespace abelianOrder

theorem pos (G : Type*) [Group G] [Finite G] : 0 < abelianOrder G := by
  obtain ⟨d⟩ := CompositionChain.exists_for G
  exact Nat.pos_of_mul_pos_left (by rw [beta_mul_abelianOrder d]; exact Nat.card_pos :
    0 < d.beta * abelianOrder G)

theorem dvd (G : Type*) [Group G] [Finite G] : abelianOrder G ∣ Nat.card G := by
  obtain ⟨d⟩ := CompositionChain.exists_for G
  rw [← beta_mul_abelianOrder d]
  exact dvd_mul_left _ _

theorem le (G : Type*) [Group G] [Finite G] : abelianOrder G ≤ Nat.card G :=
  Nat.le_of_dvd Nat.card_pos (dvd G)

theorem range (c : ChiefSeries G ⊤) (f : H →* G) (hi : Function.Injective f)
    (hs : f.range.IsSubnormal) : c.part true f.range = abelianOrder H := by
  obtain ⟨d⟩ := CompositionChain.exists_for H
  apply Nat.eq_of_mul_eq_mul_left d.beta_pos
  rw [beta_mul_abelianOrder,← c.part_range d f hi hs,c.part_order f hi]

theorem subnormal {K : Subgroup G} (hs : K.IsSubnormal) : abelianOrder K ≤ abelianOrder G := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup G)
  rw [← range c K.subtype K.subtype_injective (by rw [Subgroup.subtype_range]; exact hs),
    ← c.abelianOrder_eq]
  exact c.part_mono true le_top

theorem normal (K : Subgroup G) [h : K.Normal] : abelianOrder K ≤ abelianOrder G :=
  subnormal h.isSubnormal

theorem congr (e : H ≃* G) : abelianOrder H = abelianOrder G := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup G)
  have ht : e.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr e.surjective
  rw [← range c e.toMonoidHom e.injective (by rw [ht]; exact Subgroup.IsSubnormal.top),
    ht,c.abelianOrder_eq]

theorem of_subsingleton (G : Type*) [Group G] [Finite G] [Subsingleton G] :
    abelianOrder G = 1 :=
  le_antisymm ((le G).trans (Nat.card_unique (α := G)).le) (pos _)

theorem exists_solvable (G : Type*) [Group G] [Finite G] :
    ∃ K : Subgroup G, Group.IsSolvable K ∧ abelianOrder G ≤ Nat.card K := by
  obtain ⟨d⟩ := CompositionChain.exists_for G
  obtain ⟨K,hk,hi⟩ := d.exists_solvable
  refine ⟨K,hk, Nat.le_of_mul_le_mul_left ?_ d.beta_pos⟩
  rw [beta_mul_abelianOrder,← K.index_mul_card]
  exact Nat.mul_le_mul_right _ hi

end abelianOrder
end GI
