module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Relax

@[expose] public section

/-!
# Decks for the two list tests at a small root

The first deck has one row per block of children. Its subgroup is generated
by the stabilizer of the first child and a supplied list inside the
stabilizer of its center. The second deck has one row per center.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Position.Batches Ideals Aggregate

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d) (l : List G) (hl : listGroup l = ⊤)

theorem centerStab_index_le : (centerStab A).index ≤ A.n := by
  have h := rootCenters_mul_incidence A
  have pos : 0 < (leafStab A).relIndex (centerStab A) :=
    Nat.pos_of_mul_pos_left (h ▸ A.pos)
  calc (centerStab A).index ≤ (centerStab A).index * (leafStab A).relIndex (centerStab A) :=
        Nat.le_mul_of_pos_right _ pos
    _ = A.n := h

/-- Generators of the subgroup of a block of children. -/
def blockList (t : List G) : List G := rootLeafGens A l ++ t

include hl in
theorem blockList_eq (t : List G) :
    listGroup (blockList A l t) = leafStab A ⊔ listGroup t := by
  rw [blockList, listGroup_append, rootLeafGens_eq A l hl]

theorem block_index_le (t : List G) : (leafStab A ⊔ listGroup t).index ≤ A.n := by
  have pos : (leafStab A).index ≠ 0 := by
    rw [leafStab_index]
    exact A.pos.ne'
  have h := Subgroup.index_dvd_of_le (le_sup_left : leafStab A ≤ leafStab A ⊔ listGroup t)
  rw [leafStab_index] at h
  exact Nat.le_of_dvd A.pos h

variable [Finite G]

/-- The deck with one row per center. -/
def centerDeck : Deck G :=
  Deck.build l hl (centerStab A) (rootCenterGens A l hl) (rootCenterGens_eq A l hl) A.n
    (centerStab_index_le A)

theorem centerDeck_J : (centerDeck A l hl).J = centerStab A := rfl

/-- The deck with one row per block of children. -/
def blockDeck (t : List G) : Deck G :=
  Deck.build l hl (leafStab A ⊔ listGroup t) (blockList A l t) (blockList_eq A l hl t) A.n
    (block_index_le A t)

theorem blockDeck_le (t : List G) (ht : listGroup t ≤ centerStab A) :
    (blockDeck A l hl t).J ≤ centerStab A :=
  sup_le (leafStab_le_centerStab A) ht

theorem blockDeck_unitBase (t : List G) : UnitBase (blockDeck A l hl t) :=
  build_unitBase l hl _ _ _ _ _

theorem centerDeck_unitBase : UnitBase (centerDeck A l hl) :=
  build_unitBase l hl _ _ _ _ _

theorem blockDeck_size_le (t : List G) : (blockDeck A l hl t).size ≤ A.n := by
  rw [Deck.index]
  exact block_index_le A t

omit [Finite G] in
/-- With a unit base, the first row of a lifted demand keeps the first center. -/
theorem liftDemandDet_first_center (b : ∀ c : (vertex P R d).Center, IndexedBasis (ZMod p) (Corner c))
    (D : Deck G) (hJ : D.J ≤ centerStab A) (hs : (deckLevel A D hJ).Successful A.rules l)
    (h0 : UnitBase D) :
    (liftDemandDet A b l hl D hJ hs).c (liftDemandDet A b l hl D hJ hs).first = A.c A.first := by
  change (vertex P R d).labels.act (A.c A.first) (D.rep (deckBase D)) = A.c A.first
  rw [h0, (vertex P R d).labels.act_one]

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
