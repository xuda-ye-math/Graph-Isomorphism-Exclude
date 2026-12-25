module

public import GITheory.Abelian.Heavy.Filter

@[expose] public section

/-!
# Descent to the desired central factor

A simple quotient active on R kills any normal subgroup centralizing
R modulo its kernel. Conversely, if the update does nothing and the
commutator lies in the product of C and R, then every simple quotient
of the group modulo C would have to be both active and trivial.
-/

namespace GI.Abelian.Heavy

open Subgroup Function

variable {G : Type} [Group G] {A B C R W : Subgroup G}

theorem le_selected [C.Normal] [R.Normal] (hp : C ≤ ⁅C,C⁆ ⊔ A)
    (hc : ⁅R,C⁆ ≤ A) : C ≤ selected A R := by
  intro x hx
  constructor
  · exact (hp.trans (sup_le_sup (commutator_mono le_top le_top) le_rfl)) hx
  intro T _ _ _ p onto ha hr
  have hr' := ((inferInstance : R.Normal).map p onto).eq_bot_or_eq_top.resolve_left
    (mt (Subgroup.map_eq_bot_iff _).mp hr)
  have h := (inferInstance : C.Normal).map p onto
  apply (Subgroup.map_eq_bot_iff _).mp (h.eq_bot_or_eq_top.resolve_right ?_) hx
  intro ht
  have hz := (Subgroup.map_eq_bot_iff _).mpr (hc.trans ha)
  rw [map_commutator,hr',ht,← _root_.commutator_def,Group.IsPerfect.commutator_eq_top] at hz
  exact top_ne_bot hz

theorem selected_top [Finite G] [C.Normal] (ha : A ≤ C) (hr : commutator G ≤ C ⊔ R)
    (he : selected A R = ⊤) : C = ⊤ := by
  by_contra hne
  have := QuotientGroup.nontrivial_iff.mpr hne
  obtain ⟨N,_,_⟩ := exists_simple_quotient (G ⧸ C)
  let p := (QuotientGroup.mk' N).comp (QuotientGroup.mk' C)
  have onto : Surjective p :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have hk : C ≤ p.ker := by
    intro x hx
    change QuotientGroup.mk' N (QuotientGroup.mk' C x) = 1
    rw [show QuotientGroup.mk' C x = 1 from (QuotientGroup.eq_one_iff x).mpr hx,map_one]
  have rest : commutator G ⊔ A = ⊤ :=
    top_unique (he.ge.trans fun _ hx => hx.1)
  have perfect : Group.IsPerfect ((G ⧸ C) ⧸ N) := by
    have image := congrArg (Subgroup.map p) rest
    rw [Subgroup.map_sup,map_commutator_eq,MonoidHom.range_eq_top.mpr onto,
      ← _root_.commutator_def,(Subgroup.map_eq_bot_iff _).mpr (ha.trans hk),sup_bot_eq,
      Subgroup.map_top_of_surjective _ onto] at image
    exact ⟨image⟩
  have active : ¬ R ≤ p.ker := by
    intro kill
    have h : ⊤ ≤ p.ker :=
      rest.ge.trans (sup_le (hr.trans (sup_le hk kill)) (ha.trans hk))
    exact top_ne_bot ((Subgroup.map_top_of_surjective p onto).symm.trans
      ((Subgroup.map_eq_bot_iff _).mpr h))
  have h : ⊤ ≤ p.ker :=
    he.ge.trans fun _ hx => hx.2 _ p onto (ha.trans hk) active
  exact top_ne_bot ((Subgroup.map_top_of_surjective p onto).symm.trans
    ((Subgroup.map_eq_bot_iff _).mpr h))

theorem le_strip [C.Normal] [B.Normal] [W.Normal] (ha : A ≤ C)
    (hp : C ≤ ⁅C,C⁆ ⊔ A) (hc : ⁅B,C⁆ ≤ A) (hw : C ≤ W) : C ≤ strip A B W := by
  have h₁ : C.subgroupOf W ≤ ⁅C.subgroupOf W,C.subgroupOf W⁆ ⊔ A.subgroupOf W := by
    apply (Subgroup.map_le_map_iff_of_injective W.subtype_injective).mp
    rw [Subgroup.map_sup,map_commutator,map_subgroupOf_eq_of_le hw,
      map_subgroupOf_eq_of_le (ha.trans hw)]
    exact hp
  have h₂ : ⁅⁅B,W⁆.subgroupOf W,C.subgroupOf W⁆ ≤ A.subgroupOf W := by
    apply (Subgroup.map_le_map_iff_of_injective W.subtype_injective).mp
    rw [map_commutator,map_subgroupOf_eq_of_le hw,map_subgroupOf_eq_of_le (ha.trans hw),
      map_subgroupOf_eq_of_le (commutator_le_right B W)]
    exact (commutator_mono (commutator_le_left B W) le_rfl).trans hc
  exact (map_subgroupOf_eq_of_le hw).ge.trans (map_mono (le_selected h₁ h₂))

theorem strip_stable [Finite G] [C.Normal] [B.Normal] [W.Normal] (ha : A ≤ C)
    (hw : C ≤ W) (hu : W ≤ C ⊔ B) (he : strip A B W = W) : W = C := by
  have hsel : selected (A.subgroupOf W) (⁅B,W⁆.subgroupOf W) = ⊤ := by
    apply Subgroup.map_injective W.subtype_injective
    rw [Subgroup.map_top,subtype_range]
    exact he
  have hl : commutator W ≤ C.subgroupOf W ⊔ ⁅B,W⁆.subgroupOf W := by
    apply (Subgroup.map_le_map_iff_of_injective W.subtype_injective).mp
    rw [Subgroup.map_sup,map_commutator_eq,subtype_range,map_subgroupOf_eq_of_le hw,
      map_subgroupOf_eq_of_le (commutator_le_right B W)]
    apply (commutator_mono_left hu).trans
    rw [commutator_sup_right]
    exact sup_le_sup (commutator_le_left _ _) le_rfl
  have ht := selected_top (show A.subgroupOf W ≤ C.subgroupOf W from fun _ h => ha h) hl hsel
  rw [← map_subgroupOf_eq_of_le hw,ht,Subgroup.map_top,subtype_range]

end GI.Abelian.Heavy
