module

public import GITheory.LogSquared.Positions.RankImprimitive
public import GITheory.LogSquared.Positions.RankConstituent
public import GITheory.LogSquared.Positions.DerivedTest

@[expose] public section

/-!
# Reduction of both inequalities to perfect primitive groups
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

open Module
open scoped GI.Linear
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)} {c w : ℕ}

def ProfileSmaller (E : Type) [Field E] (c w k : ℕ) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module E W] [Finite W]
    (H : Subgroup (W ≃ₗ[E] W)), Nat.card H < k → Linear.Irreducible H.subtype →
    ProfileBound H (finrank E W) c w

def NormalProfiles (J : Subgroup (V ≃ₗ[E] V)) (c w : ℕ) : Prop :=
  ∀ (N : Subgroup J) [N.Normal], N ≠ ⊤ → ∀ U : Submodule E V,
    Test.Constituent N U → ProfileBound N (finrank E U) c w

def PerfectProfiles (E : Type) [Field E] (c w : ℕ) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module E W] [Finite W]
    (H : Subgroup (W ≃ₗ[E] W)) [Group.IsPerfect H], Linear.Primitive H →
    NormalProfiles H c w → ProfileBound H (finrank E W) c w

namespace ProfileBound
variable [Finite V]

theorem normal (hi : Linear.Primitive J) (ih : ProfileSmaller E c w (Nat.card J)) :
    NormalProfiles J c w := by
  intro N _ hn U h
  apply pull h.action (h.faithful hi)
  refine ih _ ?_ h.simple_action.range
  rw [← Nat.card_congr (MonoidHom.ofInjective (h.faithful hi)).toEquiv]
  have ht := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hn)
  rwa [Subgroup.card_top] at ht

theorem primitive (base : PerfectProfiles E c w)
    (hi : Linear.Primitive J) (h : NormalProfiles J c w) :
    ProfileBound J (finrank E V) c w := by
  by_cases hp : commutator J = ⊤
  · have : Group.IsPerfect J := ⟨hp⟩
    exact base J hi h
  have := hi.1.nontrivial
  obtain ⟨U,_,hu⟩ := Test.constituent_below (commutator J) ⊤
    (fun _ _ _ _ => Submodule.mem_top) top_ne_bot
  intro p hs
  have hd := normal_surjective hs (commutator J)
    (fun i => Test.derived_onto (coord p i) (coord_surjective hs i))
  exact (h _ hp U hu _ hd).mono U.finrank_le

theorem step (main : CFSG) (hc : RankThrough.permExponent ≤ c) (hw : 12 ≤ w)
    (base : PerfectProfiles E c w) (hi : Linear.Irreducible J.subtype)
    (ih : ProfileSmaller E c w (Nat.card J)) :
    ProfileBound J (finrank E V) c w := by
  by_cases hp : ∀ t, 2 ≤ t → IsEmpty (Linear.Blocks J t)
  · exact primitive base ⟨hi,hp⟩ (normal ⟨hi,hp⟩ ih)
  push Not at hp
  obtain ⟨m,hm,⟨B⟩⟩ := hp
  let i : Fin m := ⟨0,by omega⟩
  let _ : FiniteDimensional E V := Module.Finite.of_finite
  apply RankBlocks.imprimitive B hi i main hc hw
  refine ih _ ?_ (B.irreducible i hi).range
  apply lt_of_le_of_lt (Nat.card_le_card_of_surjective _
    (B.restrict i).rangeRestrict_surjective)
  have ht : B.fixer i ≠ ⊤ := by
    obtain ⟨g,hg⟩ := B.transitive hi i ⟨1,by omega⟩
    intro h
    have he : B.perm g i = i := show g ∈ B.fixer i from h.symm ▸ mem_top _
    exact absurd (congrArg Fin.val (hg.symm.trans he)) (by change ¬(1:ℕ) = 0; decide)
  have hl := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr ht)
  rwa [Subgroup.card_top] at hl

omit [Finite V] in
theorem of_perfect {W : Type} [AddCommGroup W] [Module E W] [Finite W]
    {H : Subgroup (W ≃ₗ[E] W)} (main : CFSG) (hc : RankThrough.permExponent ≤ c) (hw : 12 ≤ w)
    (base : PerfectProfiles E c w) (hi : Linear.Irreducible H.subtype) :
    ProfileBound H (finrank E W) c w := by
  apply step main hc hw base hi
  intro U _ _ _ L hk hh
  exact of_perfect main hc hw base hh
termination_by Nat.card H

end ProfileBound

end GI.LogSquared.Positions
end

