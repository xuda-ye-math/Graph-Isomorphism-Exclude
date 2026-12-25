module

public import GIReduce.LogSquared.Positions.StackProduct

@[expose] public section

/-!
# The empty product comparison requires only equality of two row spaces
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

open GI.FiniteAlgebra.Transport
variable [DecidableEq F]

def equalRows (l t : List V) :=
  let _ : DecidableEq V := Function.Injective.decidableEq b.equivFun.injective
  let _ := RowSpace.equality (Coordinates.fromBasis b)
  decide (RowSpace.ofRows F l = RowSpace.ofRows F t)

theorem equalRows_iff (l t : List V) :
    equalRows b l t ↔ rowSpan F l = rowSpan F t := by
  let _ : DecidableEq V := Function.Injective.decidableEq b.equivFun.injective
  let _ := RowSpace.equality (Coordinates.fromBasis b)
  exact decide_eq_true_iff.trans (RowSpace.ofRows_eq l t)

theorem equalRows_explicit (U W : Submodule F V) (l t : List V)
    (hl : rowSpan F l = U) (ht : rowSpan F t = W) :
    equalRows b l t = equalRows b (chooseRows b U) (chooseRows b W) := by
  rw [Bool.eq_iff_iff,equalRows_iff,equalRows_iff,chooseRows_span,chooseRows_span,hl,ht]

variable [IsEmpty (Heavy A w u)]

omit [Fintype ι] [DecidableEq G] [DecidableEq F] in
theorem empty_target (U W : Submodule F V) (g : HeavyProduct D) :
    g ∈ productSet D (D.context M) U W ↔ U = W := by
  change U.map ((productAction D M).act g).toLinearMap = W ↔ _
  have he : ((productAction D M).act g).toLinearMap = LinearMap.id := by
    rw [Subsingleton.elim g 1]
    exact LinearMap.ext (product_one D M)
  rw [he,Submodule.map_id]

def emptyProduct (U W : Submodule F V) : ProductSpan D (D.context M) U W := by
  by_cases he : equalRows b (chooseRows b U) (chooseRows b W)
  · rw [equalRows_iff,chooseRows_span,chooseRows_span] at he
    refine ⟨some ⟨[],1⟩,?_,?_⟩
    · ext g
      rw [empty_target,he]
      exact iff_of_true (Subsingleton.elim (1 : HeavyProduct D) g ▸
        mem_rightSet_self (listGroup []) (1 : HeavyProduct D)) rfl
    · intro c hc
      cases hc
      rw [Nat.card_unique]
      exact le_rfl
  · rw [equalRows_iff,chooseRows_span,chooseRows_span] at he
    refine ⟨none,?_,fun _ h => by contradiction⟩
    ext g
    rw [empty_target]
    exact iff_of_false (fun h => h) he

end Chart

end Mixed
end GI.LogSquared.Positions
end

