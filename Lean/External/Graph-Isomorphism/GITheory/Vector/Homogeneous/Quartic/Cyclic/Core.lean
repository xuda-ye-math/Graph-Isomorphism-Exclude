module

public import GITheory.Group.Linear.Residual

@[expose] public section

/-!
# A relative class-two core

Take the maximal subgroups among those invariant under the ambient group.
This keeps the selected subgroups normal upstairs even when conjugation
permutes simple constituents of the kernel.
-/

namespace GI.Quartic

open Subgroup

variable {G : Type*} [Group G] {K : Subgroup G} {A E : Subgroup K}

theorem centralizer_map (K : Subgroup G) (E : Subgroup K) :
    (centralizer (E : Set K)).map K.subtype =
      centralizer (E.map K.subtype : Set G) ⊓ K := by
  apply le_antisymm
  · exact le_inf (map_centralizer_le_centralizer_image _ _) (map_subtype_le _)
  rintro x ⟨hx,hk⟩
  refine ⟨⟨x,hk⟩,mem_centralizer_iff.mpr ?_,rfl⟩
  intro y hy
  exact Subtype.ext (mem_centralizer_iff.mp hx y.val ⟨y,hy,rfl⟩)

theorem ambient_centralizer [K.Normal] [(E.map K.subtype).Normal] :
    ((centralizer (E : Set K)).map K.subtype).Normal := by
  rw [centralizer_map]
  infer_instance

structure RelativeCore (K : Subgroup G) (A E : Subgroup K) : Prop where
  abelian : IsMulCommutative A
  base : (A.map K.subtype).Normal
  stable : (E.map K.subtype).Normal
  le : A ≤ E
  central : A ≤ centralizer (E : Set K)
  comm : ⁅E,E⁆ ≤ A
  center : E ⊓ centralizer (E : Set K) ≤ A
  maximal : ∀ N : Subgroup K, (N.map K.subtype).Normal →
    N ≤ centralizer (E : Set K) → ⁅N,N⁆ ≤ A → N ≤ A

namespace RelativeCore

theorem exists_for (K : Subgroup G) [K.Normal] [Finite K] :
    ∃ A E : Subgroup K, RelativeCore K A E := by
  let X := {A : Subgroup K | (A.map K.subtype).Normal ∧ IsMulCommutative A}
  obtain ⟨A,hA⟩ := (Set.toFinite X).exists_maximal
    ⟨⊥,by rw [Subgroup.map_bot]; infer_instance,inferInstance⟩
  have hna := hA.1.1
  have ha := hA.1.2
  have : A.Normal := Normal.of_map_subtype hna
  have hca : A ≤ centralizer (A : Set K) := le_centralizer_iff_isMulCommutative.mpr ha
  let Y := {E : Subgroup K | (E.map K.subtype).Normal ∧ A ≤ E ∧
    A ≤ centralizer (E : Set K) ∧ ⁅E,E⁆ ≤ A}
  obtain ⟨E,hE⟩ := (Set.toFinite Y).exists_maximal
    ⟨A,hna,le_rfl,hca,commutator_le_left _ _⟩
  have hne := hE.1.1
  have he := hE.1.2.1
  have hc := hE.1.2.2.1
  have hd := hE.1.2.2.2
  have hz : E ⊓ centralizer (E : Set K) ≤ A := by
    apply hA.2 _ (le_inf he hc)
    have := ambient_centralizer (E := E)
    refine ⟨?_,le_centralizer_iff_isMulCommutative.mp
      (inf_le_right.trans (centralizer_le inf_le_left))⟩
    rw [map_inf _ _ _ K.subtype_injective]
    infer_instance
  refine ⟨A,E,ha,hna,hne,he,hc,hd,hz,?_⟩
  intro N hn hnE hnA
  have hc' : A ≤ centralizer ((E ⊔ N : Subgroup K) : Set K) :=
    le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp hc)
      (hnE.trans (centralizer_le he)))
  have hle : E ⊔ N ≤ E := hE.2
    ⟨by rw [Subgroup.map_sup]; infer_instance,he.trans le_sup_left,hc',
      Linear.Core.sup_commutator hd hnA hnE⟩ le_sup_left
  exact (le_inf (le_sup_right.trans hle) hnE).trans hz

end RelativeCore

end GI.Quartic
