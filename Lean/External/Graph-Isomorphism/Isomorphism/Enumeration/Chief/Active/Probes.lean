module

public import Isomorphism.Enumeration.Chief.Active.Partial
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Rows
public import GIMachine.Quartic.Affine.Inspect.Central

@[expose] public section

/-!
# Product probes as consecutive matrix entries

The tests of a product are read in the order of the outer operator
list and then the original scalar probes. For the complementary group
we take two successive copies of the lift list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ProductProbes

open Formula GI.FiniteAlgebra GI.RAM.Quartic

variable {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (c : Coordinates (ZMod p) A) (L : List A)

private theorem pair_list {X Y Z : Type} (xs : List X) (ys : List Y) (f : X → Y → Z) :
    xs.flatMap (fun x => ys.map (f x)) = (xs ×ˢ ys).map fun z => f z.1 z.2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.product_cons, List.map_append, List.map_map, ih]
    rfl

theorem leftList :
    Partial.leftTests c L = (L ×ˢ c.tests).map fun z =>
      z.2.comp (LinearMap.mulLeft (ZMod p) z.1) := by
  unfold Partial.leftTests
  exact pair_list L c.tests (fun x t => t.comp (LinearMap.mulLeft (ZMod p) x))

theorem rightList :
    Partial.rightTests c L = (L ×ˢ (L ×ˢ c.tests)).map fun z =>
      z.2.2.comp (Partial.relation z.1 z.2.1) := by
  unfold Partial.rightTests
  simp_rw [pair_list]

theorem leftLength : (Partial.leftTests c L).length = L.length * c.tests.length := by
  rw [leftList,List.length_map,List.length_product]

theorem rightLength :
    (Partial.rightTests c L).length = L.length * (L.length * c.tests.length) := by
  rw [rightList,List.length_map,List.length_product,List.length_product]

theorem leftRow (T : A) : Elimination.row (Partial.leftTests c L) T =
    Coeff.vector (L ×ˢ c.tests) (fun z => z.2 (z.1*T)) := by
  rw [Elimination.row,Elimination.values,leftList,List.map_map]
  rfl

theorem rightRow (T : A) : Elimination.row (Partial.rightTests c L) T =
    Coeff.vector (L ×ˢ (L ×ˢ c.tests)) (fun z => z.2.2 (T*(z.1*z.2.1 - z.2.1*z.1))) := by
  rw [Elimination.row,Elimination.values,rightList,List.map_map]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.ProductProbes

end
