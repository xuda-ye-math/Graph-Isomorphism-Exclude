module

public import GITheory.Group.Linear.Solvable
public import GITheory.Group.Linear.Family.Restriction

@[expose] public section

/-!
# Adding a simple summand for a normal linear subgroup

If H acts irreducibly and R is normal in H, every proper R-submodule
has a disjoint nonzero simple R-submodule. Indeed a conjugate of any
minimal submodule must escape it.
-/

namespace GI.Linear.Radical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)} (R : Subgroup H)

abbrev Stable (U : Submodule K V) : Prop :=
  Family.Invariant (G := fun _ : Unit => R) Finset.univ (fun _ => H.subtype.comp R.subtype) U

def irreps : Set (Submodule K V) := {U | Stable R U ∧ U ≠ ⊥}

variable {R} {W U : Submodule K V}

theorem stable_inf (hw : Stable R W) (hu : Stable R U) : Stable R (W ⊓ U) := by
  intro i hi a v hv
  exact ⟨hw i hi a v hv.1,hu i hi a v hv.2⟩

theorem stable_sup (hw : Stable R W) (hu : Stable R U) : Stable R (W ⊔ U) := by
  intro i hi a v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  exact Submodule.mem_sup.mpr ⟨_,hw i hi a x hx,_,hu i hi a y hy,(map_add _ _ _).symm⟩

theorem irreducible (hm : Minimal (· ∈ irreps R) U) :
    Irreducible (hm.prop.1.restrict ()) := by
  have hu := hm.prop.1
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hm.prop.2,?_⟩
  intro T ht
  by_cases he : T = ⊥
  · exact Or.inl he
  have hi := Submodule.map_injective_of_injective U.subtype_injective
  have hr : T.map U.subtype ∈ irreps R := by
    refine ⟨?_,fun hb => he (hi (hb.trans (Submodule.map_bot _).symm))⟩
    rintro _ _ a _ ⟨v,hv,rfl⟩
    exact ⟨_,ht a v hv,hu.restrict_apply (Finset.mem_univ ()) a v⟩
  exact Or.inr (hi ((le_antisymm (U.map_subtype_le T) (hm.2 hr (U.map_subtype_le T))).trans
    U.map_subtype_top.symm))

variable [hR : R.Normal]

theorem stable_image (hu : Stable R U) (g : H) : Stable R (U.map g.val.toLinearMap) := by
  rintro _ _ a _ ⟨x,hx,rfl⟩
  let b : R := ⟨g⁻¹*a.val*g⁻¹⁻¹,hR.conj_mem _ a.property g⁻¹⟩
  refine ⟨_,hu () (Finset.mem_univ _) b x hx,?_⟩
  change g.val ((g⁻¹*a.val*g⁻¹⁻¹).val x) = a.val.val (g.val x)
  rw [inv_inv,← mul_apply_eq_comp,← Subgroup.coe_mul,← mul_assoc,← mul_assoc,
    mul_inv_cancel,one_mul]
  rfl

theorem stable_preimage (hu : Stable R U) (g : H) : Stable R (U.comap g.val.toLinearMap) := by
  intro _ _ a x hx
  let b : R := ⟨g*a.val*g⁻¹,hR.conj_mem _ a.property g⟩
  have he := hu () (Finset.mem_univ _) b (g.val x) hx
  change (g*a.val*g⁻¹).val (g.val x) ∈ U at he
  rw [← mul_apply_eq_comp,← Subgroup.coe_mul,inv_mul_cancel_right] at he
  exact he

theorem minimal_image (hm : Minimal (· ∈ irreps R) U) (g : H) :
    Minimal (· ∈ irreps R) (U.map g.val.toLinearMap) := by
  have hi := Submodule.map_injective_of_injective (f := g.val.toLinearMap) g.val.injective
  refine ⟨⟨stable_image hm.prop.1 g,fun he => hm.prop.2 (hi (he.trans (Submodule.map_bot _).symm))⟩,?_⟩
  intro T ht hle
  apply Submodule.map_le_iff_le_comap.mpr
  apply hm.2 ⟨stable_preimage ht.1 g,?_⟩
  · exact (Submodule.comap_mono hle).trans
      (Submodule.comap_map_eq_of_injective (f := g.val.toLinearMap) g.val.injective _).le
  · intro he
    apply ht.2
    rw [← Submodule.map_comap_eq_of_surjective (f := g.val.toLinearMap) g.val.surjective T,
      he,Submodule.map_bot]

theorem extend [Finite V] (hi : Irreducible H.subtype) (hw : Stable R W) (hne : W ≠ ⊤) :
    ∃ U, Minimal (· ∈ irreps R) U ∧ Disjoint W U := by
  have := hi.nontrivial
  obtain ⟨U,hu⟩ := (Set.toFinite (irreps R)).exists_minimal
    ⟨⊤,fun _ _ _ _ _ => Submodule.mem_top,top_ne_bot⟩
  have he : ∃ g : H, ¬ U.map g.val.toLinearMap ≤ W := by
    by_contra! hall
    let A := ⨅ g : H, W.comap g.val.toLinearMap
    have hU : U ≤ A := le_iInf (fun g => Submodule.map_le_iff_le_comap.mp (hall g))
    have ha : A = ⊤ := by
      apply (hi.invariant A ?_).resolve_left (fun hb => hu.prop.2 (bot_unique (hU.trans hb.le)))
      intro g x hx
      exact (Submodule.mem_iInf _).mpr (fun h => (Submodule.mem_iInf _).mp hx (h*g))
    apply hne
    exact top_unique (ha.ge.trans (show A ≤ W from fun _ hx => (Submodule.mem_iInf _).mp hx 1))
  obtain ⟨g,hg⟩ := he
  have hm := minimal_image hu g
  refine ⟨_,hm,disjoint_iff.mpr ?_⟩
  by_contra h
  exact hg ((hm.2 ⟨stable_inf hw hm.prop.1,h⟩ inf_le_right).trans inf_le_left)

end GI.Linear.Radical
