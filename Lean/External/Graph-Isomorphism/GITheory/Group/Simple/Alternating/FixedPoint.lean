module

public import GITheory.Group.Simple.Alternating.Stabilizer
public import GITheory.Group.Composition
public import Mathlib.GroupTheory.GroupAction.Jordan

@[expose] public section

/-!
# A large simple subgroup containing a three-cycle fixes a point

A simple permutation group of degree n and order greater than
(n-2)! has no proper subgroup of index below n-1. Consequently each
nontrivial orbit has at least n-1 points, and a transitive action is
primitive. Jordan's theorem then forces containment of the alternating
group when a three-cycle is present.
-/

namespace GI.Alternating

open Equiv MulAction

variable {G Y : Type*} [Group G] [Finite G] [IsSimpleGroup G]

theorem large_index {n : ℕ} (hsize : n.factorial < Nat.card G)
    (K : Subgroup G) (hk : K ≠ ⊤) : n < K.index := by
  by_contra! h
  obtain ⟨f, hf⟩ := embedsSym_of_index K hk h
  have hb := Nat.card_le_card_of_injective f hf
  rw [Nat.card_perm, Nat.card_fin] at hb
  exact hsize.not_ge hb

theorem large_orbit [Finite Y] [MulAction G Y] (hsize : (Nat.card Y - 2).factorial < Nat.card G)
    (x : Y) (hx : ∃ g : G, g • x ≠ x) : Nat.card Y - 2 < (orbit G x).ncard := by
  rw [← index_stabilizer]
  apply large_index hsize
  intro he
  obtain ⟨g, hg⟩ := hx
  exact hg (mem_stabilizer_iff.mp (he.symm ▸ Subgroup.mem_top g))

theorem transitive_of_no_fixed [Finite Y] [MulAction G Y] (hn : 3 ≤ Nat.card Y)
    (hsize : (Nat.card Y - 2).factorial < Nat.card G)
    (h : ∀ x : Y, ∃ g : G, g • x ≠ x) : IsPretransitive G Y := by
  constructor
  intro x y
  rcases orbit.eq_or_disjoint (G := G) y x with he | hd
  · exact mem_orbit_iff.mp (orbit_eq_iff.mp he)
  · have hb := Set.ncard_le_card (orbit G y ∪ orbit G x)
    rw [Set.ncard_union_eq hd] at hb
    have hx := large_orbit hsize x (h x)
    have hy := large_orbit hsize y (h y)
    omega

theorem primitive_of_large [Finite Y] [MulAction G Y] [IsPretransitive G Y]
    (hn : 3 ≤ Nat.card Y) (hsize : (Nat.card Y - 2).factorial < Nat.card G) :
    IsPreprimitive G Y := by
  have : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  apply (isCoatom_stabilizer_iff_preprimitive G x).mp
  have hs := index_stabilizer_of_transitive G x
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, Subgroup.index_top] at hs
    omega
  intro K hk
  by_contra hne
  have hi := large_index hsize K hne
  let A := stabilizer G x
  have h0 : (A.subgroupOf K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h1 : (A.subgroupOf K).index ≠ 1 :=
    fun h => hk.not_ge (Subgroup.subgroupOf_eq_top.mp (Subgroup.index_eq_one.mp h))
  have h2 : 2 ≤ A.relIndex K := show 2 ≤ (A.subgroupOf K).index by omega
  have hb := Nat.mul_le_mul_right K.index h2
  rw [Subgroup.relIndex_mul_index hk.le, index_stabilizer_of_transitive] at hb
  omega

theorem fixed_point [Fintype Y] [DecidableEq Y] (H : Subgroup (Perm Y)) [IsSimpleGroup H]
    (hn : 3 ≤ Nat.card Y) (hsize : (Nat.card Y - 2).factorial < Nat.card H)
    (hsmall : Nat.card H < Nat.card (alternatingGroup Y))
    (h3 : ∃ g ∈ H, g.IsThreeCycle) : ∃ y : Y, ∀ g ∈ H, g y = y := by
  by_contra! h
  have htrans : IsPretransitive H Y := transitive_of_no_fixed hn hsize (by
    intro y
    obtain ⟨g, hg, hy⟩ := h y
    exact ⟨⟨g, hg⟩, hy⟩)
  have hprim : IsPreprimitive H Y := primitive_of_large hn hsize
  obtain ⟨g, hg, hg3⟩ := h3
  have hle := Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hg3 hg
  exact hsmall.not_ge (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hle))

end GI.Alternating
