module

public import GITheory.Position.Batches.Mixed.Pick.Primitive
public import GITheory.Position.Batches.Mixed.Image
public import GITheory.Position.Batches.Mixed.Choose
public import GITheory.Position.Build.Children

@[expose] public section

/-!
# Choosing the critical block

Follow one point from an orbit down the block hierarchy. Every piece
on that path is preserved by the original point stabilizer. Thus the
entire descent costs just one point index. Use the primitive selection
at the first region with sufficiently small children.
-/

noncomputable section
namespace GI.Position.Batches.Mixed.Pick

open GI.Position.LocalAction

variable {G X : Type} [Group G] {D : Slots G X} (R : LocalAction D)
  {t n : ℕ} {P : R.Piece}

def anchor (x : X) := (RightAction.ofPerm R.move).stabilizer x

theorem fixes_anchor {x : X} {g : G} (h : g ∈ anchor R x) : R.move g x = x := by
  have h' : (R.move g)⁻¹ x = x := h
  exact (Equiv.Perm.inv_eq_iff_eq.mp h').symm

theorem descend {P : R.Piece} (x : X) (hx : x ∈ P.val) (ha : anchor R x ≤ R.stab P.val)
    (hn : 0 < n) (hs : n < P.val.card) :
    ∃ (Q : R.Piece) (A : Partition Q),
      anchor R x ≤ R.stab Q.val ∧ n < Q.val.card ∧ A.d ≤ n := by
  obtain ⟨A⟩ := exists_partition P (by omega)
  by_cases h : A.d ≤ n
  · exact ⟨P,A,ha,hs,h⟩
  let y : A.Y := Quotient.mk A.rel ⟨x,hx⟩
  have hm : x ∈ (A.piece y).val := A.mem_block.mpr ⟨hx,rfl⟩
  have he : anchor R x ≤ R.stab (A.piece y).val := by
    intro g hg
    refine A.stable ⟨g,ha hg⟩ y ?_
    rw [show y = Quotient.mk A.rel ⟨x,hx⟩ from rfl,A.translate]
    exact congrArg (Quotient.mk A.rel) (Subtype.ext (fixes_anchor R hg))
  have hc : n < (A.piece y).val.card := (lt_of_not_ge h).trans_eq (A.size y).symm
  exact descend x hm he hn hc
termination_by P.val.card
decreasing_by exact Finset.card_lt_card (A.block_lt y)

variable {R} (A : Partition P)

theorem child_section : IsSection R.move.range A.children.toPerm.range := by
  apply image_section _ _ (R.stab P.val).subtype (MonoidHom.id _) Function.surjective_id
  intro g hg
  have he : R.move g.val = 1 := MonoidHom.mem_ker.mp hg
  apply MonoidHom.mem_ker.mpr
  ext y
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective y
  change A.children.toPerm g (Quotient.mk A.rel x) = Quotient.mk A.rel x
  rw [A.translate]
  exact congrArg (Quotient.mk A.rel) (Subtype.ext (by simp [he]))

theorem union_card [DecidableEq X] (B : Finset A.Y) :
    (B.biUnion A.block).card = B.card * A.d := by
  rw [Finset.card_biUnion (show (↑B : Set A.Y).PairwiseDisjoint A.block from
    fun _ _ _ _ => A.disjoint)]
  simp only [A.size,Finset.sum_const,smul_eq_mul]

theorem union_stable [DecidableEq X] {K : Subgroup (R.stab P.val)} {B : Finset A.Y}
    (h : Holds A.children K B) :
    Holds (RightAction.ofPerm R.move) (K.map (R.stab P.val).subtype) (B.biUnion A.block) := by
  rintro g ⟨u,hu,rfl⟩ x hx
  obtain ⟨y,hy,hx⟩ := Finset.mem_biUnion.mp hx
  have he := (A.carry u⁻¹ y x).mpr hx
  rw [Subgroup.coe_inv,map_inv R.move,RightAction.toPerm_apply,inv_inv] at he
  exact Finset.mem_biUnion.mpr ⟨_,h u hu _ hy,he⟩

theorem threshold {d m : ℕ} (hd : 0 < d) (hn : 0 < n) (h : n ≤ m*d) :
    0 < roundUp n d ∧ roundUp n d ≤ m := by
  have h₁ := (roundUp_bounds n hd).1
  constructor
  · by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at h₁
    omega
  · unfold roundUp
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
    omega

variable [Finite G] [Fintype X] [DecidableEq X]

theorem choose_region (hg : SimpleBound t R.move.range) (ht : Nat.card X ≤ 2^t)
    (hn : 0 < n) (hs : n < P.val.card) (hd : A.d ≤ n)
    {x : X} (ha : anchor R x ≤ R.stab P.val) :
    ∃ (K : Subgroup G) (B : Finset X), K.index ≤ 2^(4*t^2) ∧
      n ≤ B.card ∧ B.card ≤ 4*n ∧ Holds (RightAction.ofPerm R.move) K B := by
  classical
  let := Fintype.ofFinite A.Y
  have hX : Nat.card A.Y ≤ Nat.card X := by
    refine (Nat.le_mul_of_pos_right _ A.d_pos).trans ?_
    rw [← A.card,Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have h₁ := hs.le.trans_eq A.card
  obtain ⟨h₂,h₃⟩ := threshold A.d_pos hn h₁
  obtain ⟨K,B,hi,hb,hb',he⟩ := primitive_choice A.primitive (hg.section (child_section A))
    (hX.trans ht) h₂ (h₃.trans_eq (Nat.card_eq_fintype_card (α := A.Y)))
  refine ⟨_,_,?_,?_,?_,union_stable A he⟩
  · have h₄ : (R.stab P.val).index ≤ Nat.card X :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
        (Subgroup.index_dvd_of_le ha)).trans (Selection.index_stabilizer _ _)
    rw [Subgroup.index_map_subtype]
    refine (Nat.mul_le_mul hi (h₄.trans ht)).trans ?_
    rw [← pow_add]
    have : t ≤ t^2 := Nat.le_self_pow (by decide) _
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [union_card]
    exact (roundUp_bounds _ A.d_pos).1.trans (Nat.mul_le_mul_right _ hb)
  · rw [union_card]
    refine (Nat.mul_le_mul_right _ hb').trans ?_
    rw [mul_assoc]
    have := (roundUp_bounds n A.d_pos).2
    omega

end GI.Position.Batches.Mixed.Pick
