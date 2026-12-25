module

public import GIReduce.LogSquared.Positions.LightContext

@[expose] public section

/-!
# Computing both bases only for the scheduled comparisons
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] [DecidableEq G] [Fintype ι] {r : ℕ}
    (h : LinearLayout A w u r p) (s : List A.ambient)
    {S : Type} [Group S] (η : S →* D.lifted.ambient) (B : Short A w u r)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) (x y : V) (E : Choices D R x)
    (z : D.lifted.ambient) (J : Short A w u r) (q : GeneratorCoset S)
    (a : Pivot D η R x y z B J q) (hc : D.lifted.LocalCommutes R)
    (l : List (eligible D R x B)) (hl : listGroup l = ⊤)
    (i : Ticket D R x B) (hi : i ∈ queries D R x B l hl)
    [DecidableEq F] {n : ℕ} (b : Basis (Fin n) F V)
open GI.FiniteAlgebra.Transport GI.Tables.Subset Coupling
attribute [local instance] vectorEq heavyVectors formEq forms

def keptRows := (D.presentation h s).cyclic (region B.val) R b x

theorem keptRows_spec : (keptRows D h s B R x b).length ≤ n ∧
    LinearIndependent F (keptRows D h s B R x b).get ∧
    rowSpan F (keptRows D h s B R x b) = spaceAt D R x B :=
  (D.presentation h s).cyclic_spec (region B.val) R b x

def keptBasis : Basis (Fin (keptRows D h s B R x b).length) F (spaceAt D R x B) :=
  rowsBasis _ (keptRows_spec D h s B R x b).2.2 (keptRows_spec D h s B R x b).2.1

omit [DecidableEq G] [DecidableEq F] in
include hi in
theorem ticket_length : (globalHeavy D).length i.1.1 ≤ 4*r := by
  obtain ⟨m,hm,hmem⟩ := List.mem_flatMap.mp hi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hmem
  exact (marks_iff D r _ _).mp hm

def testRows := Scalar.coordinates (E B.val) (keptBasis D h s B R x b)
  (rowList D R B.val (spaceAt D R x B) l hl i.1.1 i.1.2 r)

include hi in
theorem testRows_count :
    (testRows D h s B R x E l hl i b).length ≤ (keptRows D h s B R x b).length ^ 2 := by
  rw [sq]
  exact (scalar_rows D R B.val (spaceAt D R x B) l hl h B.property _
    (ticket_length D B R x l hl i hi) i.1.2 (E B.val) (keptBasis D h s B R x b)).1

def testBasis (hi : i ∈ queries D R x B l hl) :
    Basis (Fin (testRows D h s B R x E l hl i b).length) F (coefficient D R x E B i.1) :=
  basis D R B.val _ l hl i.1.1 i.1.2 (E B.val) (keptBasis D h s B R x b) h B.property
    (ticket_length D B R x l hl i hi)

end Chart

end Mixed
end GI.LogSquared.Positions
end

