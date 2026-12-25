module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.BridgeDerived
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Decks

@[expose] public section

/-!
# Field-fixed occurrences above the first center

Replace the stabilizer of the center by its commutator subgroup.
This keeps the original ambient action and adds at most 2^(2s)
occurrences per center. All return movements at the base occurrence
fix the scalar field pointwise.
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

variable {s : ℕ} (π : G →* Equiv.Perm (Fin s)) (inj : Function.Injective π)

abbrev centerList := Covering.inside (centerStab A) (rootCenterGens A l hl)
  (rootCenterGens_eq A l hl)

open Classical in
def derivedList :=
  (Derived.gens (π.comp (centerStab A).subtype) (centerList A l hl)).map (centerStab A).subtype

include inj in
theorem derivedList_eq : listGroup (derivedList A l hl π) =
    (commutator (centerStab A)).map (centerStab A).subtype := by
  classical
  rw [derivedList,listGroup_map,
    Derived.generated (π.comp (centerStab A).subtype) (inj.comp (centerStab A).subtype_injective)
      (centerList A l hl) (Covering.inside_top _ _ _)]

include inj in
theorem derivedIndex :
    ((commutator (centerStab A)).map (centerStab A).subtype).index ≤
      2^(2*s) * (centerStab A).index := by
  rw [Subgroup.index_map_subtype]
  exact Nat.mul_le_mul_right _ (Derived.index_le (π.comp (centerStab A).subtype)
    (inj.comp (centerStab A).subtype_injective))

variable [Finite G]

def derivedDeck : Deck G :=
  Deck.build l hl ((commutator (centerStab A)).map (centerStab A).subtype)
    (derivedList A l hl π) (derivedList_eq A l hl π inj)
    (2^(2*s) * (centerStab A).index) (derivedIndex A π inj)

theorem derivedDeck_J :
    (derivedDeck A l hl π inj).J = (commutator (centerStab A)).map (centerStab A).subtype := rfl

theorem derivedDeck_unitBase : UnitBase (derivedDeck A l hl π inj) :=
  build_unitBase l hl _ _ _ _ _

theorem derivedDeck_bound : (derivedDeck A l hl π inj).size ≤ 2^(2*s) * (centerStab A).index :=
  (derivedDeck A l hl π inj).index.le.trans (derivedIndex A π inj)

theorem derivedDeck_fix [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)] :
    (derivedDeck A l hl π inj).J ≤ SmallRoot.fieldStab (vertex P R d).motion (A.c A.first) :=
  Derived.fixes _ le_rfl

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
