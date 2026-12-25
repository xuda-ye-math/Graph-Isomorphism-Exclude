module

public import GITheory.Abelian.Types.Occurrences

@[expose] public section

/-!
# Charging one simple step of a local flag

A new type in a simple step is realized by that exact step. A single step
cannot realize two different labels. This proves the incidence bound without
choosing a composition series simultaneously in all the local modules.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable {M : Type*} [AddCommGroup M] [Module F M] {σ : LinearRight F G M}
    {A B S T : Submodule F M}

/-- A simple factor of a flag, expressed in the ambient coordinate space. -/
structure Step (σ : LinearRight F G M) (H : Subgroup G) (B S : Submodule F M) : Prop where
  small : StableOn σ H B
  large : StableOn σ H S
  strict : B < S
  adjacent : ∀ T, StableOn σ H T → B ≤ T → T ≤ S → T = B ∨ T = S

theorem predecessor [Finite M] (hs : StableOn σ H S) (hn : S ≠ ⊥) :
    ∃ B, Step σ H B S := by
  have := subspacesFinite F M
  let xs := {B | StableOn σ H B ∧ B < S}
  have hb : StableOn σ H ⊥ := by
    intro g _ x hx
    rw [show x = 0 from hx,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨B,⟨hB,hlt⟩,hmax⟩ := (Set.toFinite xs).exists_maximal
    ⟨⊥,hb,bot_lt_iff_ne_bot.mpr hn⟩
  refine ⟨B,hB,hs,hlt,fun T ht h₁ h₂ => or_iff_not_imp_right.mpr fun hn' => ?_⟩
  exact le_antisymm (hmax ⟨ht,lt_of_le_of_ne h₂ hn'⟩ h₁) h₁

variable [Finite V] {a b : Index ρ H}

def Realizes (σ : LinearRight F G M) (B S : Submodule F M) (a : Index ρ H) : Prop :=
  ∃ f : M →ₗ[F] V, Respects σ ρ H S f ∧ S.map f = simple a ∧ S ⊓ f.ker = B

theorem Step.realizes (st : Step σ H B S) (ha : Occurs σ S a) (hb : ¬ Occurs σ B a) :
    Realizes σ B S a := by
  obtain ⟨A,hA,ha,f,hf,he⟩ := ha
  obtain ⟨t,ht,hk,hm⟩ := hf.enlarge ha st.small (loses hf ha he st.small hb)
  have hsub : A ⊔ B = S := (st.adjacent _ (ha.sup st.small) le_sup_right
    (sup_le hA st.strict.le)).resolve_left fun hh =>
      hb ⟨A,le_sup_left.trans hh.le,ha,f,hf,he⟩
  rw [hsub] at ht hm
  refine ⟨t,ht,hm.trans he,?_⟩
  apply (st.adjacent _ (ht.ker st.large) (le_inf st.strict.le hk) inf_le_left).resolve_right
  intro hh
  have hz : S.map t = ⊥ := bot_unique (Submodule.map_le_iff_le_comap.mpr
    (hh.ge.trans inf_le_right))
  exact (simple_spec a).1.nonzero ((hm.trans he).symm.trans hz)

theorem Realizes.occurs (ha : Realizes σ B S a) (hs : StableOn σ H S) :
    Occurs σ S a := by
  obtain ⟨f,hf,he,_⟩ := ha
  exact ⟨S,le_rfl,hs,f,hf,he⟩

theorem Realizes.unique (hs : Semisimple ρ H) (hS : StableOn σ H S)
    (ha : Realizes σ B S a) (hb : Realizes σ B S b) : a = b := by
  obtain ⟨f,hf,he,hk⟩ := ha
  obtain ⟨t,ht,he',hk'⟩ := hb
  obtain ⟨l,hl,_,hm⟩ := hf.factor ht hS ((hk.trans hk'.symm).le.trans inf_le_right)
  rw [he,he'] at hm
  rw [he] at hl
  exact same_label hs (simple_spec a).1 (simple_spec a).2 (simple_spec b).2 hl
    hm.le (hm.symm ▸ (simple_spec b).1.nonzero)

theorem Realizes.rank [FiniteDimensional F M] (h : Realizes σ B S a) :
    degree a + finrank F B = finrank F S := by
  obtain ⟨f,_,hf,hk⟩ := h
  have hk' : (f.comp S.subtype).ker.map S.subtype = B := by
    rw [LinearMap.ker_comp,Submodule.map_comap_eq,Submodule.range_subtype,hk]
  have hr := LinearMap.finrank_range_add_finrank_ker (f.comp S.subtype)
  have hd := ((f.comp S.subtype).ker.equivMapOfInjective S.subtype S.subtype_injective).finrank_eq
  rw [hk'] at hd
  rw [LinearMap.range_comp,Submodule.range_subtype,hf,hd] at hr
  exact hr

end GI.Abelian.Types
