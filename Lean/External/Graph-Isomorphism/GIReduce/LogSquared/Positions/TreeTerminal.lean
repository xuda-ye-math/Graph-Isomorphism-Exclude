module

public import GIReduce.LogSquared.Positions.TreeMass

@[expose] public section

/-!
# Testing the exact order of the independent labels before starting a frame tree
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

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)

def productDomain := domain D (assignment D)
  ((heavyCore D).subtype_injective.comp (coordinates D).symm.injective)

abbrev productEq : DecidableEq (HeavyProduct D) :=
  inferInstanceAs (DecidableEq (∀ i : Heavy A w u, (D.chart (A.color i.val)).G))

attribute [local instance] productEq

omit [DecidableEq G] [Fintype ι] in
theorem product_finite : Finite (HeavyProduct D) :=
  Finite.of_injective _ (productDomain D).faithful

def labelCount := ∏ i : Heavy A w u, (D.chart (A.color i.val)).elements.rows.length

omit [DecidableEq X] [DecidableEq G] [Fintype ι] in
theorem labelCount_eq : labelCount D = Nat.card (HeavyProduct D) := by
  rw [labelCount,HeavyProduct,Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  let E := (D.chart (A.color i.val)).elements
  let _ := Fintype.ofList E.rows E.all
  exact E.length

def scanLabels := GI.Position.Batches.Mixed.enumerate (productGenerators D) (labelCount D)

omit [DecidableEq G] [Fintype ι] in
theorem scan_length : (scanLabels D).length ≤ labelCount D := by
  let _ := product_finite D
  exact (GI.Position.Batches.Mixed.enumerate_length _ _).trans_eq (labelCount_eq D).symm

open scoped Stack
variable [DecidableEq F]

def terminal : Stack.Cyclic (productAction D M) n := by
  let _ := product_finite D
  intro k _ f g _ _
  exact Stack.scan (Stack.action (Fin k → F) (productAction D M)) (Stack.matrices F k)
    (Stack.rowBasis b k) f g (productGenerators D) (labelCount D) (productDomain D)
    (product_top D) (labelCount_eq D).ge (fun _ _ _ => rfl)

end Chart

end Mixed
end GI.LogSquared.Positions
end

