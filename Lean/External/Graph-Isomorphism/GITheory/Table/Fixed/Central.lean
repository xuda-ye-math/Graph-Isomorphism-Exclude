module

public import GITheory.Table.Fixed.Subnormal

@[expose] public section

/-!
# Simple direct factors and a central obstruction

If a normal subgroup is maximal among those missing z, it contains
every normal nonabelian simple subgroup centralized by z. Indeed, in
the quotient by that maximal subgroup the image of z would be a
nonidentity central element of the surviving simple subgroup.
-/

namespace GI.Tables.Fixed.Component

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] {A L : Subgroup G}

theorem center_trivial (G : Type*) [Group G] [IsSimpleGroup G] [Group.IsPerfect G] :
    center G = ⊥ := by
  have h : (center G).Normal := inferInstance
  apply h.eq_bot_or_eq_top.resolve_right
  intro he
  have hc := (commutator_eq_bot_iff G).mpr (center_eq_top_iff.mp he)
  rw [Group.IsPerfect.commutator_eq_top] at hc
  exact top_ne_bot hc

theorem central_factor [IsSimpleGroup A] [Group.IsPerfect A] [L.Normal]
    (h : ¬ A ≤ L) {z : G} (hz : z ∈ centralizer (A : Set G)) (he : z ∈ A ⊔ L) : z ∈ L := by
  obtain ⟨a, ha, l, hl, rfl⟩ := mem_sup_of_normal_right.mp he
  let q := QuotientGroup.mk' L
  have hq : q l = 1 := (QuotientGroup.eq_one_iff l).mpr hl
  have hc : (⟨a,ha⟩ : A) ∈ center A := by
    apply mem_center_iff.mpr
    intro b
    apply Subtype.ext
    have hu := congrArg q (mem_centralizer_iff.mp hz b.val b.property)
    simp only [map_mul, hq, mul_one] at hu
    have hm : ⁅b.val, a⁆ ∈ A ⊓ L := by
      refine ⟨(commutator_le_self A) (commutator_mem_commutator b.property ha), ?_⟩
      apply (QuotientGroup.eq_one_iff (N := L) _).mp
      change q _ = 1
      rw [map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      exact hu
    rw [simple_inf h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at hm
    exact hm
  rw [center_trivial, mem_bot] at hc
  have ha' : a = 1 := congrArg Subtype.val hc
  rwa [ha', one_mul]

theorem maximal_contains [IsSimpleGroup A] [Group.IsPerfect A] [A.Normal]
    {z : G} (hz : z ∈ centralizer (A : Set G)) (hl : Maximal (fun K : Subgroup G =>
      K.Normal ∧ z ∉ K) L) : A ≤ L := by
  by_contra h
  have := hl.prop.1
  have he : z ∉ A ⊔ L := fun he => hl.prop.2 (central_factor h hz he)
  exact h (le_sup_left.trans (hl.le_of_ge ⟨inferInstance,he⟩ le_sup_right))

theorem maximal_missing [Finite G] (z : G) (hz : z ≠ 1) :
    ∃ L : Subgroup G, Maximal (fun K : Subgroup G => K.Normal ∧ z ∉ K) L := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let s := {K : Subgroup G | K.Normal ∧ z ∉ K}
  exact (Set.toFinite s).exists_maximal ⟨⊥, inferInstance, fun h => hz (mem_bot.mp h)⟩

end GI.Tables.Fixed.Component
