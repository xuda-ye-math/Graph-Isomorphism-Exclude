module

public import GIReduce.LogSquared.Coordinates.NativeBasis
public import GIReduce.LogSquared.Coordinates.JoinedColumns

@[expose] public section

/-! # The projected fourth-power columns and suffix pivots use the original list order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.LogSquared.Classical
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}

theorem tensorList {R : Type} (b : Basis R K V) (l : List R) :
    products K (l.map b) = (l.product l).map (b.tensorProduct b) := by
  simp only [products,List.product,List.flatMap_map,List.map_flatMap,List.map_map,
    Function.comp_def,Basis.tensorProduct_apply]

theorem fourthList (b : Basis (Fin m) K V) :
    products K (products K (List.ofFn b)) =
      (fourRows (List.finRange m)).map (fourBasis b) := by
  rw [List.ofFn_eq_map,tensorList,tensorList]
  rfl

theorem sameOrder (b : Basis (Fin m) K V) {n : ℕ} (e : m = n) :
    (Coordinates.fromBasis (b.reindex (finCongr e))).gens =
      (Coordinates.fromBasis b).gens := by
  subst n
  simp [Coordinates.fromBasis]

theorem suffix (s : List V) (hs : Spans K s) :
    (Coordinates.fromBasis (Pivots.ordered s hs)).gens = ExtensionRows.select K s := by
  unfold Pivots.ordered
  rw [sameOrder]
  simp only [Coordinates.fromBasis,Pivots.chosen,Basis.coe_mk]
  exact List.map_get_finRange _

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
