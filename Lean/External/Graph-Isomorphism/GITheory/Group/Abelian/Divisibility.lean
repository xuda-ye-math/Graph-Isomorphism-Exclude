module

public import GITheory.Group.Abelian.Subdirect

@[expose] public section

/-!
# Divisibility by the full product of abelian factors

Descend along a chief series. At a nonabelian layer use a supplement
with nilpotent intersection. The supplement index divides the layer
order, so the resulting solvable subgroup retains all abelian factors
with their full multiplicity, prime by prime.
-/

namespace GI

open Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem Supplement.index_dvd (K L : Subgroup G) [K.Normal] (he : L ⊔ K = ⊤) :
    L.index ∣ Nat.card K := by
  have hi : K.index ∣ Nat.card L := by
    rw [← relIndex_top_right,← he,relIndex_sup_right]
    exact relIndex_dvd_card _ _
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := K)))
  rw [Nat.mul_comm (Nat.card K),K.index_mul_card,← L.index_mul_card]
  exact Nat.mul_dvd_mul_left _ hi

namespace ChiefStep

variable {B U : Subgroup G} [B.Normal] [U.Normal]

theorem subgroup_divisor (h : ChiefStep B U) (P : Subgroup G) (hle : U ≤ P)
    [Group.IsSolvable (sectionGroup U P)] :
    ∃ L : Subgroup (sectionGroup B P), Group.IsSolvable L ∧ L.index ∣ price B U := by
  by_cases ha : IsMulCommutative (sectionGroup B U)
  · obtain ⟨L,hs,hi⟩ := h.solvable_mod_lower P hle
    rw [price,ite_eq_left ha] at hi ⊢
    exact ⟨L,hs,dvd_of_eq (le_antisymm hi (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := L))))⟩
  have := section_normal (B := B) (U := U)
  let K := (sectionGroup B U).subgroupOf (sectionGroup B P)
  let e : K ≃* sectionGroup B U := subgroupOfEquivOfLe (map_mono hle)
  obtain ⟨L,he,hn⟩ := Supplement.exists_supplement K
  refine ⟨L,?_,?_⟩
  · let i := inclusion (show K ⊓ L ≤ L from inf_le_right)
    apply Group.isSolvable_of_ker_le_range i ((h.project P).comp L.subtype)
    intro x hx
    exact ⟨⟨x.val,h.project_ker P hx,x.property⟩,rfl⟩
  rw [price,ite_eq_right ha,← Nat.card_congr e.toEquiv]
  exact Supplement.index_dvd _ _ he

theorem lift_divisor (h : ChiefStep B U) (P : Subgroup G) (hle : U ≤ P)
    [Group.IsSolvable (sectionGroup U P)] :
    ∃ D : Subgroup G, B ≤ D ∧ Group.IsSolvable (sectionGroup B D) ∧
      D.index ∣ price B U * P.index := by
  obtain ⟨L,hs,hi⟩ := h.subgroup_divisor P hle
  let q := QuotientGroup.mk' B
  let A := sectionGroup B P
  let E := L.map A.subtype
  have hk : q.ker = B := QuotientGroup.ker_mk' _
  refine ⟨E.comap q,hk.symm.le.trans (q.ker_le_comap E),?_,?_⟩
  · change Group.IsSolvable ((E.comap q).map q)
    rw [map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective B)]
    exact Group.isSolvable_of_surjective (A.subtype.subgroupMap_surjective L)
  have ha : A.index = P.index := by
    have hp : q.ker ≤ P := hk.le.trans (h.strict.le.trans hle)
    change (P.map q).index = _
    rw [index_map,sup_eq_left.mpr hp,MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective B),
      index_top,mul_one]
  rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective B),index_map_subtype,ha]
  exact Nat.mul_dvd_mul_right hi _

end ChiefStep

namespace ChiefSeries

theorem solvable_divisor {U : Subgroup G} (c : ChiefSeries G U) :
    ∀ [_hu : U.Normal] (P : Subgroup G), U ≤ P → Group.IsSolvable (ChiefStep.sectionGroup U P) →
      ∃ D : Subgroup G, Group.IsSolvable D ∧ D.index ∣ c.cost * P.index := by
  induction c with
  | bot =>
    intro _ P _ hs
    have hi : Function.Injective (QuotientGroup.mk' (⊥ : Subgroup G)) :=
      (MonoidHom.ker_eq_bot_iff _).mp (QuotientGroup.ker_mk' _)
    exact ⟨P,Group.isSolvable_of_isSolvable_injective
      ((QuotientGroup.mk' (⊥ : Subgroup G)).subgroupMap_injective P hi),dvd_mul_left _ _⟩
  | @step B U _ _ rest h ih =>
    intro _ P hle hsol
    obtain ⟨L,hb,hs,hi⟩ := h.lift_divisor P hle
    obtain ⟨D,hd,hind⟩ := ih L hb hs
    rw [cost,mul_assoc]
    exact ⟨D,hd,hind.trans (Nat.mul_dvd_mul_left _ hi)⟩

end ChiefSeries

theorem abelianOrder.dvd_solvable (G : Type*) [Group G] [Finite G] :
    ∃ D : Subgroup G, Group.IsSolvable D ∧ abelianOrder G ∣ Nat.card D := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup G)
  obtain ⟨d⟩ := CompositionChain.exists_for G
  have ht : Group.IsSolvable (ChiefStep.sectionGroup (⊤ : Subgroup G) ⊤) := by
    rw [show ChiefStep.sectionGroup (⊤ : Subgroup G) ⊤ = ⊥ from
      (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' _).symm.le]
    infer_instance
  obtain ⟨D,hs,hi⟩ := c.solvable_divisor ⊤ le_rfl ht
  rw [index_top,mul_one,c.cost_eq_beta d] at hi
  refine ⟨D,hs,Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := D))) ?_⟩
  rw [D.index_mul_card,← beta_mul_abelianOrder d]
  exact Nat.mul_dvd_mul_right hi _

end GI
