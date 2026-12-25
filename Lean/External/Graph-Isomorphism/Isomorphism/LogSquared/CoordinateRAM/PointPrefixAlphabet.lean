module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixAtlas

@[expose] public section

/-! # The two frame alphabets have one common length, counted over heavy sites -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
open GI.RAM.ShortRead PrefixRead
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


variable (a : PointBoard)
abbrev heavySize (j : Heavy a.A a.w a.u) :=
  (alphabet a.D (Main a.D).subtype (main_names a.D) j).rows.length

theorem vector_sum :
    a.vectorList.rows.length =
      ∑ i : Fin (heavyOrder a.D).length, a.heavySize ((heavyOrder a.D).get i) := by
  dsimp only [vectorList,frameVectors,together]
  rw [List.length_flatMap,← Fin.sum_ofFn]
  apply congrArg List.sum
  simp only [List.length_map]
  exact (List.ofFn_getElem_eq_map (heavyOrder a.D) a.heavySize).symm

theorem forms_size : a.formList.rows.length = a.vectorList.rows.length := by
  dsimp only [vectorList,formList,frameVectors,frameForms,together,dualAlphabet]
  simp only [List.length_flatMap,List.map_map,Function.comp_def,List.length_map]

def Sizes (Γ : Formula.Context α) (x : α → PointBoard) :=
  Num (Γ.bindFin fun i => (heavyOrder (x i).D).length)
    (fun z => (x z.1).heavySize ((heavyOrder (x z.1).D).get z.2))

theorem Sizes.total (h : Sizes Γ x) (s : Names Γ x) :
    Num Γ (fun i => (x i).vectorList.rows.length) :=
  (s.heavyList.count.sumFin (f := fun i j => (x i).heavySize ((heavyOrder (x i).D).get j)) h).congr
    (fun i => (x i).vector_sum.symm)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
