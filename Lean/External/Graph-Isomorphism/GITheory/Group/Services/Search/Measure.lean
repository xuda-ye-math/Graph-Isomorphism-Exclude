module

public import Mathlib.Data.Fintype.Lattice
public import GITheory.Group.Affine.Regular

@[expose] public section

/-!
# The Chermak–Delgado measure in a primitive permutation group

A subgroup of maximal measure and least order is normal and abelian.
In a faithful primitive action its order is at most the degree. Thus
the centralizer of a subgroup of index m has order at most m times
the degree. We will use this with a two-point stabilizer.
-/

namespace GI.Service.Measure

open Subgroup

variable {G : Type*} [Group G] [Finite G]

abbrev C (A : Subgroup G) := centralizer (A : Set G)

noncomputable def weight (A : Subgroup G) := Nat.card A * Nat.card (C A)

theorem positive (A : Subgroup G) : 0 < weight A := Nat.mul_pos Nat.card_pos Nat.card_pos

omit [Finite G] in
theorem rel {A B : Subgroup G} (h : A ≤ B) : Nat.card A * A.relIndex B = Nat.card B := by
  have he := (A.subgroupOf B).card_mul_index
  rw [Nat.card_congr (subgroupOfEquivOfLe h).toEquiv] at he
  exact he

theorem mul_le (A B : Subgroup G) :
    Nat.card A * Nat.card B ≤ Nat.card (A ⊓ B : Subgroup G) * Nat.card (A ⊔ B : Subgroup G) := by
  have ha := rel (show A ⊓ B ≤ A from inf_le_left)
  rw [inf_relIndex_left] at ha
  have hb := rel (show B ≤ A ⊔ B from le_sup_right)
  rw [← ha,← hb,mul_assoc,mul_comm _ (B.relIndex _)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (relIndex_le_of_le_right le_sup_left
    (by rw [relIndex]; exact index_ne_zero_of_finite)))

theorem lattice (A B : Subgroup G) : weight A * weight B ≤ weight (A ⊓ B) * weight (A ⊔ B) := by
  have hi : C A ⊔ C B ≤ C (A ⊓ B) :=
    sup_le (centralizer_le (Set.inter_subset_left)) (centralizer_le (Set.inter_subset_right))
  have hs : C A ⊓ C B ≤ C (A ⊔ B) := by
    apply le_centralizer_iff.mpr
    exact sup_le (le_centralizer_iff.mp inf_le_left) (le_centralizer_iff.mp inf_le_right)
  have he := (mul_le (C A) (C B)).trans
    (Nat.mul_le_mul (card_le_of_le hs) (card_le_of_le hi))
  unfold weight
  rw [mul_mul_mul_comm,mul_mul_mul_comm (Nat.card (A ⊓ B : Subgroup G)),
    mul_comm (Nat.card (C (A ⊓ B)))]
  exact Nat.mul_le_mul (mul_le A B) he

theorem maximizer (G : Type*) [Group G] [Finite G] :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ ∀ B : Subgroup G, weight B ≤ weight A := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  obtain ⟨M,hM⟩ := Finite.exists_max (weight (G := G))
  have : Nonempty {B : Subgroup G // ∀ K : Subgroup G, weight K ≤ weight B} := ⟨M,hM⟩
  obtain ⟨⟨A,hA⟩,hmin⟩ := Finite.exists_min
    (fun B : {B : Subgroup G // ∀ K : Subgroup G, weight K ≤ weight B} => Nat.card B.val)
  have least (B : Subgroup G) (hb : weight A ≤ weight B) : A ≤ B := by
    have hm : weight A ≤ weight (A ⊓ B) := Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left _ hb).trans ((lattice A B).trans
        (Nat.mul_le_mul_left _ (hA _)))) (positive _)
    have he : A ⊓ B = A := eq_of_le_of_card_ge inf_le_left
      (hmin ⟨_,fun K => (hA K).trans hm⟩)
    exact inf_eq_left.mp he
  refine ⟨A,?_,le_centralizer_iff_isMulCommutative.mp (least (C A) ?_),hA⟩
  · constructor
    intro x hx g
    let e := MulAut.conj g
    have hl : (C A).map e.toMonoidHom ≤ C (A.map e.toMonoidHom) := by
      rw [C, C, coe_map]
      exact map_centralizer_le_centralizer_image _ _
    have hk := card_le_of_le hl
    rw [card_map_of_injective e.injective] at hk
    have he := eq_of_le_of_card_ge (least (A.map e.toMonoidHom) (by
      rw [weight,weight,card_map_of_injective e.injective]
      exact Nat.mul_le_mul_left _ hk)) (card_map_of_injective e.injective).le
    exact he.symm ▸ mem_map_of_mem e.toMonoidHom hx
  rw [weight,weight,mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_of_le (le_centralizer_iff.mp le_rfl))

theorem centralizer_bound {X : Type*} [Finite X] {ρ : RightAction G X}
    (hp : ρ.Primitive) (hf : Function.Injective ρ.toPerm) (K : Subgroup G) :
    Nat.card (C K) ≤ Nat.card X * K.index := by
  obtain ⟨A,hn,ha,hm⟩ := maximizer G
  have hc : Nat.card A ≤ Nat.card X := by
    by_cases he : A = ⊥
    · have := hp.nontrivial
      rw [he,Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩]
      exact Nat.card_pos
    exact (hp.abelian_card hf he).le
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := K))
  apply (hm K).trans
  exact (Nat.mul_le_mul hc (card_le_card_group (C A))).trans (by
    rw [← K.card_mul_index,mul_left_comm])

end GI.Service.Measure
