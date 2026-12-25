module

public import GITheory.Group.Height.Outer.Catalog
public import GITheory.Group.Height.Outer.Index
public import GITheory.Group.Height.Giant.Noncentral

@[expose] public section

/-!
# Noncentral layers using the local height estimate

Only one coordinate type from the chosen minimal normal subgroup
occurs in the exclusion of a nonabelian layer. Both the simple section
and the budget that excludes it are made explicit.
-/

namespace GI.Height.Giant

open Subgroup ChiefStep OuterBudget

variable {G : Type} [Group G] [Finite G] {A B E : Subgroup G}
    [A.Normal] [B.Normal] [E.Normal] {t : ℕ}

omit [Finite G] in
theorem Lift.indices_of_no_section {T I : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    [Finite I] [IsSimpleGroup (sectionGroup A B)] [Group.IsPerfect (sectionGroup A B)]
    (h : Lift A B) (hc : ¬ E ≤ Large.central B) (he : E ≤ A) (f : E ≃* (I → T))
    (hs : ¬ IsSection (Simple.Outer T) (sectionGroup A B)) :
    IsSection (Equiv.Perm I) (sectionGroup A B) := by
  let e := (subgroupOfEquivOfLe (he.trans h.strict.le)).trans f
  let p := (QuotientGroup.mk' A).subgroupMap B
  have hp := (QuotientGroup.mk' A).subgroupMap_surjective B
  have hm : E.subgroupOf B ≤ p.ker := fun x hx =>
    MonoidHom.mem_ker.mpr (Subtype.ext ((QuotientGroup.eq_one_iff x.val).mpr (he hx)))
  have hk := index_kernel_of_no_section e p hp hm (h.centralizer_in hc he) hs
  obtain ⟨q,hq,_⟩ := Simple.descend_range _ p hp hk
  exact ⟨_,q,hq⟩

theorem Chosen.exclude_power {T I : Type} [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] [Finite I] [Nonempty I]
    (h : Chosen t A B) (main : CFSG.Factors) (low : LowAt CFSG.Scale.floor T)
    (ht : cutoff ≤ t) (hm : volume E ≤ t) (he : E ≤ A)
    (hc : ¬ E ≤ Large.central B) (e : E ≃* (I → T)) : False := by
  have := h.simple
  have := h.perfect
  rw [volume.power e] at hm
  have hv := (Nat.le_mul_of_pos_left _ (Nat.card_pos (α := I))).trans hm
  have hr := (Nat.le_mul_of_pos_right _ (volume.pos T)).trans hm
  have hs := h.toLift.indices_of_no_section hc he e
    (low.no_large_section h.ordinary ht hv h.high)
  exact no_small_action main h.ordinary ht h.high hr (hs.embedsSym_perm le_rfl)

theorem Chosen.abelian_of_estimates (h : Chosen t A B)
    (main : CFSG.Factors) (outer : EstimatesAt CFSG.Scale.floor)
    (ht : cutoff ≤ t) (ha : volume A ≤ t) (hu : MinimalNormal E) (he : E ≤ A)
    (hc : ¬ E ≤ Large.central B) : IsMulCommutative E := by
  by_contra hn
  obtain ⟨T,_,_,_,_,I,_,_,⟨e⟩⟩ := hu.power hn
  exact h.exclude_power main (outer T) ht ((volume.injective _ (inclusion_injective he)).trans ha)
    he hc e

end GI.Height.Giant
