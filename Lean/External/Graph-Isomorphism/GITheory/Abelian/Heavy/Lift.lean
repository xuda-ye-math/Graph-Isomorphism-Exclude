module

public import GITheory.Abelian.Heavy.Projection

@[expose] public section

/-!
# Detecting a central factor in a cover

The denominator A is the kernel of the presentation. The search uses
a normal series with abelian or nonabelian chief sections. A subgroup
meeting the test projects onto the chosen chief section with central
kernel, and conversely each accepted subgroup meets this test where
its preimage first appears in the series.
-/

namespace GI.Abelian.Heavy

open GI.Height Subgroup Function ChiefStep

variable {G K : Type} [Group G] [Group K]
    {A B U W : Subgroup G} [B.Normal] [U.Normal]

/-- The kind of section supplied by the normal series routine. -/
structure Layer (B U : Subgroup G) [B.Normal] [U.Normal] : Prop where
  strict : B < U
  kind : IsMulCommutative (sectionGroup B U) ∨
    Group.IsPerfect (sectionGroup B U) ∧ ChiefStep B U

structure Pass (A B U W : Subgroup G) : Prop where
  spans : W ⊔ B = U
  central : ⁅B,W⁆ ≤ A
  perfect : W ≤ ⁅W,W⁆ ⊔ A

theorem Layer.chief (layer : Layer B U) (le : A ≤ B)
    (hp : W ≤ ⁅W,W⁆ ⊔ A) (hu : W ≤ U) (hn : ¬ W ≤ B) :
    ChiefStep B U ∧ ¬ IsMulCommutative (sectionGroup B U) := by
  have ha : ¬ IsMulCommutative (sectionGroup B U) := by
    intro hab
    have hz : ⁅U,U⁆.map (QuotientGroup.mk' B) = ⊥ := by
      rw [Subgroup.map_commutator]
      exact commutator_self_eq_bot_iff.mpr hab
    have hl := (Subgroup.map_eq_bot_iff _).mp hz
    rw [QuotientGroup.ker_mk'] at hl
    exact hn (hp.trans (sup_le ((commutator_mono hu hu).trans hl) le))
  exact ⟨(layer.kind.resolve_left ha).2,ha⟩

variable {π : G →* K}

omit [U.Normal] in
theorem central_image (onto : Surjective π) (ker : π.ker = A) (le : A ≤ B)
    (spans : W ⊔ B = U) (hc : ⁅B,W⁆ ≤ A) :
    ∃ f : K →* (G ⧸ B), Surjective f ∧ (W.map π).map f = sectionGroup B U ∧
      f.ker ≤ Subgroup.centralizer (W.map π : Set K) := by
  let q := QuotientGroup.mk' B
  obtain ⟨f,hf⟩ := Simple.descend π onto q
    (ker.le.trans (le.trans (QuotientGroup.ker_mk' B).ge))
  have hcomp : f.comp π = q := MonoidHom.ext hf
  refine ⟨f,?_,?_,?_⟩
  · intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective B x
    exact ⟨π g,hf g⟩
  · rw [Subgroup.map_map,hcomp,← spans,sectionGroup,Subgroup.map_sup,
      (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' B).ge,sup_bot_eq]
  · have hb : f.ker ≤ B.map π := by
      intro k hk
      obtain ⟨x,rfl⟩ := onto k
      exact ⟨x,(QuotientGroup.eq_one_iff x).mp ((hf x).symm.trans
        (MonoidHom.mem_ker.mp hk)),rfl⟩
    apply hb.trans
    rw [← commutator_eq_bot_iff_le_centralizer,← Subgroup.map_commutator]
    exact (Subgroup.map_eq_bot_iff _).mpr (hc.trans ker.ge)

variable [Finite G] [Finite K]

theorem strict_iff {E : Subgroup K} [E.Normal] (chief : ChiefStep B U)
    (hna : ¬ IsMulCommutative (sectionGroup B U)) {f : K →* (G ⧸ B)}
    (he : E.map f = sectionGroup B U) (hc : f.ker ≤ Subgroup.centralizer (E : Set K)) :
    2 * (mass (K ⧸ E) + mass (center E)) < mass (E ⧸ center E) ↔
      2 * mass K < 3 * mass (sectionGroup B U) := by
  have := section_normal (B := B) (U := U)
  obtain ⟨e⟩ := center_equiv chief.section_minimal hna he hc
  have := mass.congr e
  have := Accept.split E
  omega

theorem Layer.sound [W.Normal] (layer : Layer B U) (onto : Surjective π) (ker : π.ker = A)
    (le : A ≤ B) (pass : Pass A B U W)
    (heavy : 2 * mass K < 3 * mass (sectionGroup B U)) :
    let _ := (inferInstance : W.Normal).map π onto
    Accept (W.map π) := by
  have hne : ¬ W ≤ B := fun h =>
    layer.strict.ne ((sup_eq_right.mpr h).symm.trans pass.spans)
  obtain ⟨chief,hna⟩ := layer.chief le pass.perfect (le_sup_left.trans pass.spans.le) hne
  obtain ⟨f,hf,image,hc⟩ := central_image onto ker le pass.spans pass.central
  have := section_normal (B := B) (U := U)
  have := (inferInstance : W.Normal).map π onto
  have hp : Group.IsPerfect (W.map π) := by
    rw [Subgroup.isPerfect_iff]
    have h := Subgroup.map_mono (f := π) pass.perfect
    rw [Subgroup.map_sup,Subgroup.map_commutator,(Subgroup.map_eq_bot_iff _).mpr ker.ge,
      sup_bot_eq] at h
    exact le_antisymm (commutator_le_self _) h
  exact ⟨hp,separation_of_minimal hf chief.section_minimal image hc,
    (strict_iff chief hna image hc).mpr heavy⟩

theorem Layer.complete {E : Subgroup K} [E.Normal]
    (layer : Layer B U) (onto : Surjective π) (ker : π.ker = A) (le : A ≤ B)
    (accept : Accept E) (enter : E.comap π ≤ U) (outside : ¬ E.comap π ≤ B) :
    Pass A B U (E.comap π) ∧ 2 * mass K < 3 * mass (sectionGroup B U) := by
  let C := E.comap π
  have hc : C.Normal := Subgroup.normal_comap _
  have image : C.map π = E := map_comap_eq_self_of_surjective onto E
  have := accept.perfect
  have hp : C ≤ ⁅C,C⁆ ⊔ A := by
    have h : C.map π ≤ ⁅C,C⁆.map π := by
      rw [Subgroup.map_commutator,image,commutator_eq_self]
    have he := map_le_iff_le_comap.mp h
    rwa [comap_map_eq,ker] at he
  have central : ⁅B,C⁆ ≤ A := by
    have nb := (inferInstance : B.Normal).map π onto
    have hb := (accept.separation (B.map π) nb).resolve_left fun h =>
      outside ((Subgroup.comap_mono (f := π) h).trans
        (comap_map_eq_self (ker.le.trans le)).le)
    rw [← ker,← Subgroup.map_eq_bot_iff,Subgroup.map_commutator,image,
      commutator_eq_bot_iff_le_centralizer]
    exact hb
  obtain ⟨chief,hna⟩ := layer.chief le hp enter outside
  have spans : C ⊔ B = U :=
    (chief.gap _ inferInstance le_sup_right (sup_le enter layer.strict.le)).resolve_left
      fun h => outside (le_sup_left.trans h.le)
  obtain ⟨f,_,he,hc'⟩ := central_image onto ker le spans central
  rw [image] at he hc'
  exact ⟨⟨spans,central,hp⟩,(strict_iff chief hna he hc').mp accept.strict⟩

end GI.Abelian.Heavy
