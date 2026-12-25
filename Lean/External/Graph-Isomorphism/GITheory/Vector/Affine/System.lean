module

public import GITheory.Vector.Affine.Glue

@[expose] public section

/-!
# Isolating a single active factor

The groups can overlap on the affine kernel. For a nonprincipal
cocycle, the complementary product of some factor must fix a
nonzero vector. Otherwise each factor separately admits a fixed
point and the gluing lemma makes the cocycle principal.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra Subgroup

variable {F G V I : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V) (f : G → V)

def rest (A : I → Subgroup G) (i : I) : Subgroup G :=
  ⨆ j, ⨆ _ : j ≠ i, A j

structure System (M : Subgroup G) (I : Type*) where
  A : I → Subgroup G
  together : (⨆ i, A i) = M
  normalized : ∀ i, M ≤ normalizer (A i : Set G)
  comm : ∀ i, CommuteOn ρ f (A i) (rest A i)
  labels : RightAction G I
  moves : ∀ (i : I) (g a : G), a ∈ A i ↔ g⁻¹*a*g ∈ A (labels.act i g)
  transitive : ∀ i j, ∃ g, labels.act i g = j

namespace System

variable {ρ f} {M : Subgroup G} (S : System ρ f M I)

theorem inside (i : I) : S.A i ≤ M := (le_iSup _ i).trans S.together.le

theorem outside {i j : I} (h : j ≠ i) : S.A j ≤ rest S.A i :=
  le_iSup₂_of_le j h le_rfl

theorem full (i : I) : S.A i ⊔ rest S.A i = M := by
  refine le_antisymm (sup_le (S.inside i) (iSup₂_le fun j _ => S.inside j))
    (S.together.ge.trans (iSup_le fun j => ?_))
  by_cases h : j = i
  · exact h.symm ▸ le_sup_left
  · exact (S.outside h).trans le_sup_right

theorem rest_normal (i : I) : M ≤ normalizer (rest S.A i : Set G) := by
  intro g hg
  rw [mem_normalizer_iff_map_conj_eq,rest,Subgroup.map_iSup]
  refine iSup_congr fun j => ?_
  rw [Subgroup.map_iSup]
  exact iSup_congr fun _ => mem_normalizer_iff_map_conj_eq.mp (S.normalized j hg)

variable [Finite V] [M.Normal] (hs : ρ.Simple)

include hs in
theorem factors (i : I) : Semisimple ρ (S.A i) :=
  (semisimple_normal hs M).restrict (S.inside i) (S.normalized i)

include hs in
theorem other (i : I) : Semisimple ρ (rest S.A i) :=
  (semisimple_normal hs M).restrict (le_sup_right.trans (S.full i).le) (S.rest_normal i)

variable [Finite G] [Finite I] (hc : ρ.Cocycle f)

include S hs hc in
theorem principal_of_noFixed (hz : ∀ i, NoFixed ρ (rest S.A i)) : PrincipalOn ρ f M := by
  classical
  let _ := Fintype.ofFinite I
  have h₁ (i : I) := commuting hc (S.comm i) (S.other hs i) (hz i)
  have h₂ (s : Finset I) : PrincipalOn ρ f (s.sup S.A) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact ⟨0,fun g hg => by rw [mem_bot.mp hg,map_zero,sub_zero,ρ.cocycle_one f hc]⟩
    | @insert i s hi ih =>
      have hle : s.sup S.A ≤ rest S.A i :=
        Finset.sup_le fun j hj => S.outside (fun h => hi (h ▸ hj))
      rw [Finset.sup_insert,sup_comm]
      exact glue hc ((S.comm i).right hle).flip (S.factors hs i) ih (h₁ i)
  have he := h₂ Finset.univ
  simpa only [Finset.sup_eq_iSup,Finset.mem_univ,iSup_true,S.together] using he

include S hs hc in
theorem some_fixed (hm : NoFixed ρ M) (hn : ¬ Principal ρ f) :
    ∃ i, fixed ρ (rest S.A i) ≠ ⊥ := by
  by_contra! h
  exact hn (normal ρ f hc M hm (S.principal_of_noFixed hs hc
    (fun i v hv => (Submodule.eq_bot_iff _).mp (h i) v hv)))

end System
end GI.Vector.Affine
