module

public import GITheory.Vector.Affine.Constituents

@[expose] public section

/-!
# Restricting semisimple modules along a normal chain

The sum of the simple submodules for a normal subgroup is
invariant under its normalizer. Every simple module for the
larger group meets that sum and is therefore contained in it.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {J H : Subgroup G} {U : Submodule F V}

theorem Constituent.conjugate (h : Constituent ρ J U) {g : G}
    (hg : g ∈ Subgroup.normalizer (J : Set G)) :
    Constituent ρ J (U.map (ρ.act g)) := by
  apply h.image ρ _ (ρ.bijective g).1
  · intro a ha
    refine ⟨g*a*g⁻¹,(Subgroup.mem_normalizer_iff.mp hg a).mp ha,fun v => ?_⟩
    rw [← ρ.act_mul,← ρ.act_mul,inv_mul_cancel_right]
  · intro a ha
    have e := (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer _).inv_mem hg) a).mp ha
    rw [inv_inv] at e
    refine ⟨g⁻¹*a*g,e,fun v => ?_⟩
    rw [← ρ.act_mul,← ρ.act_mul,← mul_assoc,mul_inv_cancel_left]

def socle (ρ : LinearRight F G V) (J : Subgroup G) :=
  ⨆ U : {U // Constituent ρ J U}, U.val

theorem Constituent.le_socle (h : Constituent ρ J U) : U ≤ socle ρ J :=
  le_iSup (fun U : {U // Constituent ρ J U} => U.val) ⟨U,h⟩

theorem socle_stable (h : H ≤ Subgroup.normalizer (J : Set G)) :
    StableOn ρ H (socle ρ J) := by
  intro g hg v hv
  have e : (socle ρ J).map (ρ.act g) ≤ socle ρ J := by
    unfold socle
    rw [Submodule.map_iSup]
    exact iSup_le fun U => (U.property.conjugate (h hg)).le_socle
  exact e ⟨v,hv,rfl⟩

theorem Semisimple.restrict [Finite V] (h : Semisimple ρ H)
    (hj : J ≤ H) (hn : H ≤ Subgroup.normalizer (J : Set G)) : Semisimple ρ J := by
  have hs : socle ρ J = ⊤ := by
    apply h
    intro U hu
    obtain ⟨W,hw,hle⟩ := (hu.stable.mono hj).contains hu.nonzero
    have hx := hu.minimal _ (hu.stable.inf (socle_stable hn)) inf_le_left
    have he : U ⊓ socle ρ J ≠ ⊥ := fun e =>
      hw.nonzero (bot_unique ((le_inf hle hw.le_socle).trans e.le))
    exact (hx.resolve_left he).ge.trans inf_le_right
  intro T ht
  exact top_unique (hs.ge.trans (iSup_le fun U => ht U.val U.property))

theorem semisimple_normal [Finite V] (h : ρ.Simple) (J : Subgroup G) [J.Normal] :
    Semisimple ρ J :=
  (semisimple_of_simple h).restrict le_top (Subgroup.normalizer_eq_top J).ge

end GI.Vector.Affine
