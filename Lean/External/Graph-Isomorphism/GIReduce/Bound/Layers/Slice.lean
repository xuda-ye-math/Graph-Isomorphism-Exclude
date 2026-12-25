module

public import GIReduce.Bound.Small.Listing
public import GITheory.Group.Services.Search.Quotient
public import GITheory.Group.Services.Chief

@[expose] public section

/-!
# Short normal generators on a fixed top cover

A whole sequence of enlarged denominators will use the same cover.
Its normal subgroups are given by at most the square of the degree
in generators. Orders and inclusions are computed by sifting.
-/

namespace GI.Faithful.Layer

open GI.Service GI.ChiefStep

variable {d : ℕ}

structure Slice (J : TopBase d) where
  group : Subgroup J.cover.group
  normal : group.Normal
  gens : List J.cover.group
  generated : listGroup gens = group
  length : gens.length ≤ J.degree^2

attribute [instance] Slice.normal

namespace Slice

variable (J : TopBase d)

def ofList (K : Subgroup J.cover.group) [K.Normal] (l : List J.cover.group)
    (hl : listGroup l = K) : Slice J where
  group := K
  normal := inferInstance
  gens := J.domain.reduce l
  generated := (J.domain.reduce_eq l).trans hl
  length := by simpa only [Fintype.card_fin] using J.domain.reduce_bound l

def start := ofList J J.cover.denominator J.cover.relations J.cover.denominator_generated

def full := ofList J ⊤ J.cover.generators J.cover.generated

variable {J} (B U : Slice J)

def contains (g : J.cover.group) := J.domain.member B.gens g

theorem contains_iff (g : J.cover.group) : B.contains g ↔ g ∈ B.group := by
  rw [contains,J.domain.member_iff,B.generated]

abbrev membership : DecidablePred (· ∈ B.group) :=
  fun g => decidable_of_iff _ (B.contains_iff g)

def included := B.gens.all U.contains

theorem included_iff : B.included U ↔ B.group ≤ U.group := by
  rw [included,List.all_eq_true,← B.generated,listGroup,Subgroup.closure_le]
  exact ⟨fun h _ hg => (U.contains_iff _).mp (h _ hg),
    fun h _ hg => (U.contains_iff _).mpr (h hg)⟩

abbrev leTest : Decidable (B.group ≤ U.group) := decidable_of_iff _ (B.included_iff U)

noncomputable def rank := Nat.log 2 (Nat.card B.group)

theorem rank_mono (h : B.group < U.group) : B.rank < U.rank := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [Nat.pow_succ']
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2
    (Nat.card_pos (α := B.group)).ne')).trans (subgroup_doubles h)

theorem rank_bound : B.rank ≤ J.degree ^ 2 := by
  have h := card_le_degree_pow J.domain.ρ J.domain.faithful
  rw [Nat.card_fin,← Nat.pow_two] at h
  have he := Nat.log_mono_right (b := 2) ((Subgroup.card_le_card_group B.group).trans h)
  rwa [Nat.log_pow (by decide : 1 < 2)] at he

abbrev factor := sectionGroup B.group U.group

theorem card_mul (h : B.group ≤ U.group) :
    Nat.card B.group * Nat.card (B.factor U) = Nat.card U.group := by
  let q := QuotientGroup.mk' B.group
  let f := q.subgroupMap U.group
  have hk : Nat.card f.ker = Nat.card B.group := by
    rw [← Subgroup.card_map_of_injective (K := f.ker) U.group.subtype_injective]
    change Nat.card (((q.subgroupMap U.group).ker).map U.group.subtype) = _
    rw [Subgroup.ker_subgroupMap,Subgroup.subgroupOf_map_subtype,
      show q.ker = B.group from QuotientGroup.ker_mk' _,inf_eq_left.mpr h]
  have he := QuotientGroup.quotientKerEquivOfSurjective f (q.subgroupMap_surjective U.group)
  rw [← hk,← Nat.card_congr he.toEquiv,← Subgroup.index_eq_card]
  exact f.ker.card_mul_index

def width := J.domain.order U.gens / J.domain.order B.gens

theorem width_eq (h : B.group ≤ U.group) : B.width U = Nat.card (B.factor U) := by
  rw [width,J.domain.order_eq,J.domain.order_eq,U.generated,B.generated,← B.card_mul U h,
    Nat.mul_div_cancel_left _ Nat.card_pos]

end Slice
end GI.Faithful.Layer
