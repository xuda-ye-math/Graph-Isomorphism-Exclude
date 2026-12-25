module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockRank

@[expose] public section

/-! # Test a covector by the columns of the original matrix -/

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
open GI.Position.Equalizer GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Affine.Chart GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead

namespace Letters
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
open Module

theorem value (v w : I → F) :
    (Pi.basisFun F I).toDual v w = ∑ j, w j * v j := by
  conv_lhs => rw [← (Pi.basisFun F I).sum_repr w]
  simp only [map_sum,map_smul,Basis.toDual_apply_left,smul_eq_mul,Pi.basisFun_repr]

theorem dualTest (A : Matrix I I F) (v : I → F) :
    A.mulVecLin.dualMap ((Pi.basisFun F I).toDual v) = (Pi.basisFun F I).toDual v ↔
      ∀ k, (∑ j, A j k * v j) = v k := by
  have eq (k : I) :
      A.mulVecLin.dualMap ((Pi.basisFun F I).toDual v) ((Pi.basisFun F I) k) =
        ∑ j, A j k * v j := by
    change (Pi.basisFun F I).toDual v (A.mulVecLin ((Pi.basisFun F I) k)) = _
    rw [value,Pi.basisFun_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
    rfl
  constructor
  · intro h k
    rw [← eq,h,Basis.toDual_apply_left,Pi.basisFun_repr]
  · intro h
    apply (Pi.basisFun F I).ext
    intro k
    rw [eq,h,Basis.toDual_apply_left,Pi.basisFun_repr]

end Letters

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
