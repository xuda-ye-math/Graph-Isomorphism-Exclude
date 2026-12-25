module

public import GITheory.Group.Height.Giant.Center
public import GITheory.Group.Height.Giant.Order

@[expose] public section

/-!
# Noncentral layers below the selected factor

A noncentral normal subgroup below the kernel gives a section of
its automorphism group. For a power of a nonabelian simple group,
Schreier solvability forces this section through the action on the
coordinates. This is impossible for a sufficiently large top factor.
-/

namespace GI.Height.Giant

open Subgroup ChiefStep

universe u

variable {G : Type u} [Group G] {A B E : Subgroup G} [A.Normal] [B.Normal] [E.Normal]

namespace Lift

theorem centralizer (h : Lift A B) (hc : ¬ E ≤ Large.central B) (he : E ≤ A) :
    B ⊓ Subgroup.centralizer (E : Set G) ≤ A := by
  apply h.proper _ inferInstance
  apply lt_of_le_not_ge inf_le_left
  intro hle
  exact hc (le_inf (he.trans h.strict.le) (le_centralizer_iff.mp (hle.trans inf_le_right)))

theorem centralizer_in (h : Lift A B) (hc : ¬ E ≤ Large.central B) (he : E ≤ A) :
    Subgroup.centralizer (E.subgroupOf B : Set B) ≤ ((QuotientGroup.mk' A).subgroupMap B).ker := by
  intro b hb
  have hz : b.val ∈ Subgroup.centralizer (E : Set G) := by
    apply mem_centralizer_iff.mpr
    intro e he'
    let u : B := ⟨e,h.strict.le (he he')⟩
    exact congrArg Subtype.val (mem_centralizer_iff.mp hb u he')
  have ha := h.centralizer hc he (show b.val ∈ B ⊓ Subgroup.centralizer (E : Set G) from
    ⟨b.property,hz⟩)
  exact MonoidHom.mem_ker.mpr (Subtype.ext ((QuotientGroup.eq_one_iff b.val).mpr ha))

theorem automorphism_section (h : Lift A B) (hc : ¬ E ≤ Large.central B) (he : E ≤ A) :
    IsSection (MulAut E) (sectionGroup A B) := by
  let e := subgroupOfEquivOfLe (he.trans h.strict.le)
  let f := Simple.conjugation e
  let p := (QuotientGroup.mk' A).subgroupMap B
  have hk : f.ker ≤ p.ker := (Simple.conjugation_kernel e).le.trans (h.centralizer_in hc he)
  obtain ⟨q,hq,_⟩ := Simple.descend_range f p ((QuotientGroup.mk' A).subgroupMap_surjective B) hk
  exact ⟨f.range,q,hq⟩

theorem size [Finite G] (h : Lift A B) (hc : ¬ E ≤ Large.central B) (he : E ≤ A) :
    volume (sectionGroup A B) ≤ 4*volume E^2 :=
  (volume.of_section (h.automorphism_section hc he)).trans (volume.aut E)

theorem permutation_section {T I : Type u} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    [Group.IsSolvable (Simple.Outer T)] [Finite I]
    [IsSimpleGroup (sectionGroup A B)] [Group.IsPerfect (sectionGroup A B)]
    (h : Lift A B) (hc : ¬ E ≤ Large.central B) (he : E ≤ A) (f : E ≃* (I → T)) :
    IsSection (Equiv.Perm I) (sectionGroup A B) := by
  let e := (subgroupOfEquivOfLe (he.trans h.strict.le)).trans f
  let p := (QuotientGroup.mk' A).subgroupMap B
  have hp := (QuotientGroup.mk' A).subgroupMap_surjective B
  have hm : E.subgroupOf B ≤ p.ker := fun x hx =>
    MonoidHom.mem_ker.mpr (Subtype.ext ((QuotientGroup.eq_one_iff x.val).mpr (he hx)))
  have hk := Simple.index_kernel e p hp hm (h.centralizer_in hc he)
  obtain ⟨q,hq,_⟩ := Simple.descend_range _ p hp hk
  exact ⟨_,q,hq⟩

end Lift

variable {Q : Type} [Group Q] [Finite Q] {D F U : Subgroup Q}
    [D.Normal] [F.Normal] [U.Normal] {t : ℕ}

theorem Chosen.abelian (h : Chosen t D F)
    (main : CFSG.Factors)
    (schreier : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
      Group.IsSolvable (Simple.Outer T))
    (ht : cutoff ≤ t) (hd : volume D ≤ t) (hu : MinimalNormal U) (he : U ≤ D)
    (hc : ¬ U ≤ Large.central F) : IsMulCommutative U := by
  have := h.simple
  have := h.perfect
  by_contra hn
  obtain ⟨T,_,_,_,_,I,_,_,⟨e⟩⟩ := hu.power hn
  have := schreier T
  have hr : Nat.card I ≤ t := by
    have hh := (volume.injective _ (inclusion_injective he)).trans hd
    rw [volume.power e] at hh
    exact (Nat.le_mul_of_pos_right _ (volume.pos T)).trans hh
  have hs := h.toLift.permutation_section hc he e
  exact no_small_action main h.ordinary ht h.high hr (hs.embedsSym_perm le_rfl)

end GI.Height.Giant

