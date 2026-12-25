module

public import GITheory.Group.Abelian.Subdirect

@[expose] public section

/-!
# A maximal normal subgroup of class at most two

Choose a maximal abelian normal subgroup A and then a maximal normal
subgroup E containing A with [E,E] ≤ A ≤ Z(E). Then A is exactly
the center of E. Inside the centralizer of E, any solvable normal
subgroup of the original group lies in A.
-/

namespace GI.Linear

open Subgroup

variable {G : Type*} [Group G]

structure Core (A E : Subgroup G) : Prop where
  le : A ≤ E
  central : A ≤ centralizer (E : Set G)
  comm : ⁅E,E⁆ ≤ A
  center : E ⊓ centralizer (E : Set G) ≤ A
  maximal : ∀ N : Subgroup G, N.Normal → N ≤ centralizer (E : Set G) → ⁅N,N⁆ ≤ A → N ≤ A

namespace Core

private theorem commuting_sup {L M : Subgroup G} (hl : L ≤ centralizer (L : Set G))
    (hm : M ≤ centralizer (M : Set G)) (h : M ≤ centralizer (L : Set G)) :
    L ⊔ M ≤ centralizer ((L ⊔ M : Subgroup G) : Set G) := by
  apply sup_le
  · exact le_centralizer_iff.mpr (sup_le hl h)
  · exact le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp h) hm)

theorem sup_commutator {A E N : Subgroup G} [A.Normal]
    (he : ⁅E,E⁆ ≤ A) (hn : ⁅N,N⁆ ≤ A) (hc : N ≤ centralizer (E : Set G)) :
    ⁅E ⊔ N,E ⊔ N⁆ ≤ A := by
  let p := QuotientGroup.mk' A
  have iff (L M : Subgroup G) : ⁅L,M⁆ ≤ A ↔ L.map p ≤ centralizer (M.map p : Set (G ⧸ A)) := by
    rw [← commutator_eq_bot_iff_le_centralizer,← map_commutator,Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  rw [iff,Subgroup.map_sup]
  exact commuting_sup ((iff E E).mp he) ((iff N N).mp hn)
    ((iff N E).mp ((commutator_eq_bot_iff_le_centralizer.mpr hc).le.trans bot_le))

theorem exists_for (G : Type*) [Group G] [Finite G] :
    ∃ A E : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ E.Normal ∧ Core A E := by
  let X := {A : Subgroup G | A.Normal ∧ IsMulCommutative A}
  obtain ⟨A,hA⟩ := (Set.toFinite X).exists_maximal ⟨⊥,inferInstance,inferInstance⟩
  have hna := hA.1.1
  have ha := hA.1.2
  have hca : A ≤ centralizer (A : Set G) := le_centralizer_iff_isMulCommutative.mpr ha
  let Y := {E : Subgroup G | E.Normal ∧ A ≤ E ∧ A ≤ centralizer (E : Set G) ∧ ⁅E,E⁆ ≤ A}
  obtain ⟨E,hE⟩ := (Set.toFinite Y).exists_maximal
    ⟨A,hna,le_rfl,hca,commutator_le_left _ _⟩
  have hne := hE.1.1
  have he := hE.1.2.1
  have hc := hE.1.2.2.1
  have hd := hE.1.2.2.2
  have hz : E ⊓ centralizer (E : Set G) ≤ A := by
    apply hA.2 _ (le_inf he hc)
    exact ⟨inferInstance,le_centralizer_iff_isMulCommutative.mp
      (inf_le_right.trans (centralizer_le inf_le_left))⟩
  refine ⟨A,E,hna,ha,hne,he,hc,hd,hz,?_⟩
  intro N hn hnE hnA
  have hc' : A ≤ centralizer ((E ⊔ N : Subgroup G) : Set G) :=
    le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp hc)
      (hnE.trans (centralizer_le he)))
  have hle : E ⊔ N ≤ E := hE.2
    ⟨inferInstance,he.trans le_sup_left,hc',sup_commutator hd hnA hnE⟩ le_sup_left
  exact (le_inf (le_sup_right.trans hle) hnE).trans hz

variable {A E : Subgroup G} (h : Core A E)
include h

theorem abelian : IsMulCommutative A :=
  le_centralizer_iff_isMulCommutative.mp (h.central.trans (centralizer_le h.le))

theorem solvable_le (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    (hn : N ≤ centralizer (E : Set G)) : N ≤ A := by
  obtain ⟨n,he⟩ := Group.IsSolvable.solvable (G := N)
  have hu : (Subgroup.derivedSeries N n).map N.subtype ≤ A := by rw [he,Subgroup.map_bot]; exact bot_le
  clear he
  induction n with
  | zero => rwa [Subgroup.derivedSeries_zero,Subgroup.map_top,subtype_range] at hu
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ,map_commutator] at hu
    exact ih (h.maximal _ inferInstance ((map_subtype_le _).trans hn) hu)

theorem solvable_centralizer [E.Normal] [Group.IsSolvable G] :
    centralizer (E : Set G) = A :=
  le_antisymm (h.solvable_le _ le_rfl) h.central

end Core
end GI.Linear
