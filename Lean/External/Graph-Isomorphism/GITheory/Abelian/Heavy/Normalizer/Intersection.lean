module

public import GITheory.Group.Abelian.Subdirect

@[expose] public section

/-!
# Simultaneous local kernels up to a solvable image

For normal subgroups the commutator lies in the intersection. The same
argument after mapping to a quotient puts successive derived groups of a
common image inside images of successively more intersections.
-/

namespace GI.Abelian.Heavy.Normalizer

open Subgroup

variable {G A ι : Type*} [Group G] [Group A] (q : G →* A)
    (U : Subgroup G) (L : ι → Subgroup G) [∀ i, (L i).Normal]

theorem derived_intersection (h : ∀ i, U.map q ≤ (L i).map q) (s : Finset ι) :
    (Subgroup.derivedSeries (U.map q) s.card).map (U.map q).subtype ≤
      (⨅ i ∈ s, L i).map q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,Subgroup.derivedSeries_zero,Subgroup.map_top,subtype_range]
    exact map_mono (le_iInf fun _ => le_iInf fun he => (Finset.notMem_empty _ he).elim)
  | @insert i s hi ih =>
    let M := ⨅ j ∈ s, L j
    have : M.Normal := normal_iInf_normal fun j => normal_iInf_normal fun _ => inferInstance
    have hu : (Subgroup.derivedSeries (U.map q) s.card).map (U.map q).subtype ≤ (L i).map q :=
      (map_subtype_le _).trans (h i)
    rw [Finset.card_insert_of_notMem hi,Subgroup.derivedSeries_succ,map_commutator,Finset.iInf_insert]
    exact (commutator_mono hu ih).trans
      ((map_commutator (L i) M q).ge.trans (map_mono (commutator_le_inf (L i) M)))

theorem solvable_intersection [Fintype ι] (h : ∀ i, U.map q ≤ (L i).map q)
    (hk : ⁅⨅ i, L i, ⨅ i, L i⁆ ≤ q.ker) : Group.IsSolvable (U.map q) := by
  have hd := derived_intersection q U L h Finset.univ
  simp only [Finset.mem_univ,iInf_true] at hd
  refine ⟨⟨Finset.univ.card (α := ι) + 1,?_⟩⟩
  apply map_injective (U.map q).subtype_injective
  rw [Subgroup.map_bot,Subgroup.derivedSeries_succ,map_commutator]
  exact bot_unique ((commutator_mono hd hd).trans
    ((map_commutator _ _ q).ge.trans ((Subgroup.map_eq_bot_iff _).mpr hk).le))

/-- The derived subgroup centralizes N if the original subgroup
centralizes its intersection with a containing normal subgroup. -/
theorem centralizes_derived {P N M : Subgroup G} [P.Normal] [N.Normal] (hp : M ≤ P)
    (hc : M ≤ centralizer ((P ⊓ N : Subgroup G) : Set G)) :
    ⁅M,M⁆ ≤ centralizer (N : Set G) := by
  have h : ⁅⁅M,N⁆,M⁆ = ⊥ := by
    rw [commutator_comm _ M]
    exact bot_unique ((commutator_mono_right ((commutator_mono_left hp).trans
      (commutator_le_inf P N))).trans (commutator_eq_bot_iff_le_centralizer.mpr hc).le)
  exact commutator_eq_bot_iff_le_centralizer.mp
    (commutator_commutator_eq_bot_of_rotate h (by rw [commutator_comm N M]; exact h))

end GI.Abelian.Heavy.Normalizer
