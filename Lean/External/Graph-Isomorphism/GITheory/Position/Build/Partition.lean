module

public import GITheory.Position.Build.Piece

@[expose] public section

/-!
# Primitive child action and equal fibers

A child is stored as a set of original positions. The fibers of the
quotient map keep track of the labels without any choice of lift in
the permutation action.
-/

noncomputable section
namespace GI.Position.LocalAction

variable {S X : Type*} [Group S] {D : Slots S X} {R : LocalAction D}

structure Partition (P : R.Piece) where
  rel : Setoid P.val
  maximal : (R.internal P).MaximalPartition rel

theorem exists_partition (P : R.Piece) (hp : P.val.card ≠ 1) :
    Nonempty (Partition P) := by
  have hpos := Finset.card_pos.mpr P.property.nonempty
  have : Nontrivial P.val := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    omega)
  obtain ⟨r,hr⟩ := (R.internal P).exists_maximalPartition
  exact ⟨r, hr⟩

namespace Partition

variable {P : R.Piece} (A : Partition P)

abbrev Y := Quotient A.rel

def children : RightAction (R.stab P.val) A.Y :=
  (R.internal P).onBlocks A.rel A.maximal.invariant

theorem primitive : A.children.Primitive := A.maximal.primitive (R.transitive P)

theorem two : 2 ≤ Nat.card A.Y := A.maximal.card.1

def fiber (y : A.Y) := {x : P.val // Quotient.mk A.rel x = y}

instance (y : A.Y) : Finite (A.fiber y) := by unfold fiber; infer_instance

def embed (y : A.Y) : A.fiber y ↪ X :=
  ⟨fun x => x.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩

def block (y : A.Y) : Finset X :=
  let := Fintype.ofFinite (A.fiber y)
  Finset.univ.map (A.embed y)

theorem mem_block {x : X} {y : A.Y} :
    x ∈ A.block y ↔ ∃ h : x ∈ P.val, Quotient.mk A.rel ⟨x,h⟩ = y := by
  simp only [block, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.val.property,z.property⟩
  · rintro ⟨hx,he⟩
    exact ⟨⟨⟨x,hx⟩,he⟩,rfl⟩

theorem block_nonempty (y : A.Y) : (A.block y).Nonempty := by
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective y
  exact ⟨x.val,A.mem_block.mpr ⟨x.property,rfl⟩⟩

theorem covers (x : X) (hx : x ∈ P.val) : ∃ y, x ∈ A.block y :=
  ⟨Quotient.mk A.rel ⟨x,hx⟩,A.mem_block.mpr ⟨hx,rfl⟩⟩

theorem disjoint {y z : A.Y} (h : y ≠ z) : Disjoint (A.block y) (A.block z) := by
  apply Finset.disjoint_left.mpr
  intro x hx hz
  obtain ⟨_,hy⟩ := A.mem_block.mp hx
  obtain ⟨_,hz⟩ := A.mem_block.mp hz
  exact h (hy.symm.trans hz)

theorem block_injective : Function.Injective A.block := by
  intro y z he
  obtain ⟨x,hx⟩ := A.block_nonempty y
  exact by_contra fun hn => Finset.disjoint_left.mp (A.disjoint hn) hx (he ▸ hx)

theorem block_card (y : A.Y) : (A.block y).card = Nat.card (A.fiber y) := by
  let := Fintype.ofFinite (A.fiber y)
  rw [block,Finset.card_map,Finset.card_univ,Nat.card_eq_fintype_card]

def d := (A.block (Quotient.mk A.rel
  ⟨P.property.nonempty.choose,P.property.nonempty.choose_spec⟩)).card

theorem size (y : A.Y) : (A.block y).card = A.d := by
  unfold d
  rw [A.block_card,A.block_card]
  exact (R.transitive P).equal_blocks A.maximal.invariant _ _

theorem d_pos : 0 < A.d := by
  unfold d
  exact Finset.card_pos.mpr (A.block_nonempty _)

theorem card : P.val.card = Nat.card A.Y * A.d := by
  classical
  let := Fintype.ofFinite A.Y
  have hu : Finset.univ.biUnion A.block = P.val := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_,h⟩ => (A.mem_block.mp h).choose, A.covers x⟩
  have hd : (↑(Finset.univ : Finset A.Y) : Set A.Y).PairwiseDisjoint A.block :=
    fun _ _ _ _ => A.disjoint
  rw [← hu,Finset.card_biUnion hd,Nat.card_eq_fintype_card]
  simp only [A.size, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem block_lt (y : A.Y) : A.block y ⊂ P.val := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hx => (A.mem_block.mp hx).choose, ?_⟩
  intro he
  have hm := Nat.mul_lt_mul_of_pos_right (show 1 < Nat.card A.Y from A.two) A.d_pos
  rw [one_mul,← A.card, ← A.size y] at hm
  exact hm.ne (congrArg Finset.card he)

end Partition
end GI.Position.LocalAction
