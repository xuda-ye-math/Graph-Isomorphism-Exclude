module

public import GITheory.Auxiliary.SingleExponential.Forest.Side

@[expose] public section

/-!
# Paying for a balanced split

An oversized class has enough total squared support to pay for fixing
a single half of the reference children. The same subset is used for
each member, and all its two-piece refinements are inserted together.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Tree.Crown

open Equiv GI.Position.Batches.Mixed

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} (R : T.Crown H) (u : T.tops H)
  (s : Finset (T.children u.val))

def halve := ((Primitive.setwise ⊤ (s : Set (T.children u.val))).comap
  ((alternatingGroup (T.children u.val)).subtype.comp (R.project u))).map H.subtype

theorem halve_index : (R.halve u s).relIndex H ≤ 2 ^ (T.children u.val).card := by
  rw [halve,Subgroup.relIndex,Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective,← Fintype.card_coe]
  exact setwise_index _ _

def pickSide (b : Bool) := if b then s else sᶜ

include R in
theorem balance (hs : s.card = (T.children u.val).card / 2) (b : Bool) :
    2 ≤ (pickSide u s b).card ∧
    3 * (pickSide u s b).card ≤ 2 * (T.children u.val).card := by
  have := (R.large u).1
  cases b <;> simp only [pickSide,ite_false,ite_true,Bool.false_eq_true,
    Finset.card_compl,Fintype.card_coe] <;> omega

def halveTree (hs : s.card = (T.children u.val).card / 2) :
    T.Bisect H (R.halve u s) (R.members u) where
  valid := R.valid
  le := Subgroup.map_subtype_le _
  tops := R.member_top u
  piece v b := R.side u v (pickSide u s b)
  patch v b := R.side_patch u v (R.balance u s hs b).1 (R.balance u s hs b).2
  cover v := R.side_cover u v s
  apart v := R.side_apart u v s
  fixed := by
    rintro v b _ ⟨g,hg,rfl⟩
    have ht : Stable (R.project u g).val s := fun x => (hg.2 x).symm
    apply R.side_fixed u v g
    cases b
    · exact ht.compl
    exact ht
  size v b := by
    rw [R.side_card,R.size u v,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (R.balance u s hs b).2

theorem halve_step (hs : s.card = (T.children u.val).card / 2)
    (hl : Fintype.card X ≤ 12 * (R.area u).card) :
    T.Step H (R.halveTree u s hs).result (R.halve u s) ∧
    (R.halveTree u s hs).result.bank (R.halve u s) < T.bank H := by
  have := (R.large u).1
  have hp : 0 < Fintype.card X :=
    (Finset.card_pos.mpr (T.inhabited _ (T.top_node u.property))).trans_le
      (Finset.card_le_univ _)
  rw [area,Finset.card_biUnion ((T.separate H).subset (R.member_top u)).disjoint] at hl
  refine (R.halveTree u s hs).step (by omega) hp ?_ hl (R.halve_index u s)
  intro v hv
  rw [R.size u ⟨v,hv⟩]
  exact Nat.le_mul_of_pos_right _ (R.width_pos (R.asTop u ⟨v,hv⟩))

theorem support_step (hl : Fintype.card X ≤ 12 * (R.area u).card) :
    ∃ U K, T.Step H U K ∧ U.bank K < T.bank H := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (T.children u.val)))
    (n := (T.children u.val).card / 2) (by rw [Finset.card_univ,Fintype.card_coe]; omega)
  exact ⟨_,_,R.halve_step u s hs hl⟩

end GI.Auxiliary.SingleExponential.Forest.Tree.Crown
