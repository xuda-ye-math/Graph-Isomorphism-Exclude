module

public import GITheory.Group.Height.Alignment.Supports

@[expose] public section

/-!
# The main quotient and the quotient by the support product

Conjugation on the support product and passage modulo that product
are jointly faithful. Every nontrivial normal subgroup of the main
quotient contains the inner image. In particular any further proper
quotient factors through the residual quotient.
-/

namespace GI.Height.Alignment

open Function Subgroup

variable {G : Type} [Group G] (W : Subgroup G) [W.Normal]

abbrev Main := G ⧸ centralizer (W : Set G)

abbrev mainMap : G →* Main W := QuotientGroup.mk' (centralizer (W : Set G))

def innerImage : Subgroup (Main W) := W.map (mainMap W)

instance innerImage_normal : (innerImage W).Normal :=
  (inferInstance : W.Normal).map _ (QuotientGroup.mk'_surjective _)

variable {W}

theorem joint (hc : center W = ⊥) (x : G)
    (hm : mainMap W x = 1) (hq : QuotientGroup.mk' W x = 1) : x = 1 := by
  have hw : x ∈ W := (QuotientGroup.eq_one_iff x).mp hq
  have he : x ∈ centralizer (W : Set G) := (QuotientGroup.eq_one_iff _).mp hm
  have h : (⟨x,hw⟩ : W) ∈ center W :=
    mem_center_iff.mpr fun w => Subtype.ext (mem_centralizer_iff.mp he _ w.property)
  rw [hc,mem_bot] at h
  exact congrArg (fun z : W => z.val) h

theorem inner_injective (hc : center W = ⊥) :
    Injective ((mainMap W).comp W.subtype) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  exact bot_unique fun x hx => mem_bot.mpr (Subtype.ext
    (joint hc _ hx ((QuotientGroup.eq_one_iff x.val).mpr x.property)))

noncomputable def innerEquiv (hc : center W = ⊥) : W ≃* innerImage W :=
  (MonoidHom.ofInjective (inner_injective hc)).trans
    (MulEquiv.subgroupCongr (by rw [MonoidHom.range_comp,range_subtype]; rfl))

theorem inner_le (hw : MinimalNormal W) (N : Subgroup (Main W)) [N.Normal] (hn : N ≠ ⊥) :
    innerImage W ≤ N := by
  apply map_le_iff_le_comap.mpr
  apply hw.inf_eq_bot_or_le.resolve_left
  intro he
  have hz : N.comap (mainMap W) ≤ centralizer (W : Set G) := by
    apply commutator_eq_bot_iff_le_centralizer.mp
    apply bot_unique
    exact (commutator_le_inf _ W).trans ((inf_comm _ W).le.trans he.le)
  apply hn
  apply bot_unique
  intro y hy
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (centralizer (W : Set G)) y
  exact mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr (hz hy))

theorem inner_minimal (hw : MinimalNormal W) (hc : center W = ⊥) :
    MinimalNormal (innerImage W) := by
  have : Nontrivial W := W.nontrivial_iff_ne_bot.mpr hw.nontrivial
  have : Nontrivial (innerImage W) := (innerEquiv hc).injective.nontrivial
  refine ⟨(innerImage W).nontrivial_iff_ne_bot.mp this,?_⟩
  intro N _ h
  exact or_iff_not_imp_left.mpr fun hn => le_antisymm h (inner_le hw N hn)

theorem inner_unique (hw : MinimalNormal W) (hc : center W = ⊥)
    (N : Subgroup (Main W)) [N.Normal] (h : MinimalNormal N) : innerImage W = N :=
  (h.minimal _ inferInstance (inner_le hw N h.nontrivial)).resolve_left
    (inner_minimal hw hc).nontrivial

variable [Finite G] {j : ℕ}

theorem main_mass (hc : center W = ⊥) : mass W ≤ mass (Main W) :=
  mass.injective _ (inner_injective hc)

theorem main_height (hu : At (j+1) G) (hn : ¬ At j G) (hc : center (residual j G) = ⊥) :
    height G = height (Main (residual j G)) := by
  apply le_antisymm _ (height.quotient _)
  apply (height.le_iff.mpr hu).trans
  by_contra! h
  have hm : At j (Main (residual j G)) := height.le_iff.mp (Nat.le_of_lt_succ h)
  have hl := residual.le hm
  apply hn
  apply residual.bot.mp
  exact bot_unique fun x hx => mem_bot.mpr (joint hc x
    ((QuotientGroup.eq_one_iff _).mpr (hl hx)) ((QuotientGroup.eq_one_iff _).mpr hx))

theorem proper_main {H : Type} [Group H] [Finite H] (hw : MinimalNormal W)
    (hu : At j (G ⧸ W)) (q : Main W →* H) (hq : Surjective q) (hn : q.ker ≠ ⊥) :
    At j H := by
  have hk : (QuotientGroup.mk' W).ker ≤ (q.comp (mainMap W)).ker := by
    rw [QuotientGroup.ker_mk']
    exact fun x hx => inner_le hw _ hn (mem_map_of_mem _ hx)
  obtain ⟨f,hf⟩ := Simple.descend _ (QuotientGroup.mk'_surjective W) _ hk
  apply hu.image f
  intro y
  obtain ⟨z,rfl⟩ := hq y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (centralizer (W : Set G)) z
  exact ⟨_,hf x⟩

end GI.Height.Alignment
