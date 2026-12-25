module

public import GITheory.Group.Height.Subquotient

@[expose] public section

/-!
# Minimal ambient normal lifts of a chief factor of largest price

Choose an ambient normal subgroup of minimum inclusion attaining the
largest price in the interval. Its top chief factor still has that
price, and every proper ambient normal subgroup is killed by the map
to that factor. This formulation does not fix a chief series.
-/

namespace GI.Height.Giant

open Subgroup ChiefStep

universe u

variable {G : Type u} [Group G] {V A B : Subgroup G}

structure Lift (A B : Subgroup G) [A.Normal] [B.Normal] : Prop where
  strict : A < B
  proper : ∀ D : Subgroup G, D.Normal → D < B → D ≤ A

namespace Lift

variable [A.Normal] [B.Normal]

theorem chief (h : Lift A B) : ChiefStep A B := by
  refine ⟨h.strict,?_⟩
  intro D hn ha hb
  exact hb.eq_or_lt.symm.imp (fun hl => le_antisymm (h.proper D hn hl) ha) id

theorem locate [Finite G] (V : Subgroup G) [V.Normal] (hp : 0 < peak V) :
    ∃ (A B : Subgroup G) (_ : A.Normal) (_ : B.Normal), Lift A B ∧ B ≤ V ∧
      peak (sectionGroup A B) = peak V := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let s := {B : Subgroup G | B.Normal ∧ B ≤ V ∧ peak B = peak V}
  obtain ⟨B,⟨hn,hb,he⟩,hm⟩ := (Set.toFinite s).exists_minimal ⟨V,inferInstance,le_rfl,rfl⟩
  have hne : B ≠ ⊥ := fun hz => hp.ne ((peak.zero _).symm.trans (hz ▸ he))
  obtain ⟨A,ha,hs⟩ := exists_chief_below hne
  have hlt (D : Subgroup G) (hd : D.Normal) (h : D < B) : peak D < peak V :=
    lt_of_le_of_ne ((peak.normal h.le).trans he.le) fun hx =>
      h.not_ge (hm ⟨hd,h.le.trans hb,hx⟩ h.le)
  have hu : peak (sectionGroup A B) = peak V := by
    have := hlt A ha hs.strict
    rw [peak.interval hs.strict.le] at he
    omega
  refine ⟨A,B,ha,hn,⟨hs.strict,?_⟩,hb,hu⟩
  intro D hd h
  let q := QuotientGroup.mk' A
  have := section_normal (B := A) (U := B)
  rcases hs.section_minimal.minimal (D.map q) (hd.map _ (QuotientGroup.mk'_surjective A))
    (map_mono h.le) with hz|hz
  · exact (D.map_eq_bot_iff.mp hz).trans (QuotientGroup.ker_mk' A).le
  have hlo := peak.image (q.subgroupMap D) (q.subgroupMap_surjective D)
  change peak (D.map q) ≤ peak D at hlo
  rw [hz,hu] at hlo
  exact ((hlt D hd h).not_ge hlo).elim

variable {E : Subgroup G} [E.Normal]

theorem quotient (h : Lift A B) (he : E ≤ A) :
    let _ := section_normal (B := E) (U := A)
    let _ := section_normal (B := E) (U := B)
    Lift (sectionGroup E A) (sectionGroup E B) := by
  let q := QuotientGroup.mk' E
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective E
  have ha : q.ker ≤ A := (QuotientGroup.ker_mk' E).le.trans he
  have hb := ha.trans h.strict.le
  refine ⟨lt_of_le_not_ge (map_mono h.strict.le) ?_,?_⟩
  · intro hh
    have hl := comap_mono (f := q) hh
    change (B.map q).comap q ≤ (A.map q).comap q at hl
    rw [comap_map_eq_self ha,comap_map_eq_self hb] at hl
    exact h.strict.not_ge hl
  intro D hd hD
  have hb' : D.comap q ≤ B :=
    (comap_mono hD.le).trans (comap_map_eq_self hb).le
  have hl := h.proper (D.comap q) (hd.comap _) (lt_of_le_not_ge hb' fun hh =>
    hD.not_ge (map_le_iff_le_comap.mpr hh))
  exact (map_comap_eq_self_of_surjective hq D).ge.trans (map_mono hl)

noncomputable def quotientEquiv (he : E ≤ A) :
    let _ := section_normal (B := E) (U := A)
    sectionGroup (sectionGroup E A) (sectionGroup E B) ≃* sectionGroup A B := by
  let _ := section_normal (B := E) (U := A)
  let e := QuotientGroup.quotientQuotientEquivQuotient E A he
  refine (e.subgroupMap _).trans (MulEquiv.subgroupCongr ?_)
  unfold sectionGroup
  rw [Subgroup.map_map,Subgroup.map_map]
  rfl

end Lift
end GI.Height.Giant

