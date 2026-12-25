module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixAccess

@[expose] public section

/-! # The primal right action and its dual at two distinct vector addresses -/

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
open Module
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]

theorem dualImage (A : Matrix I I F) (x y : I → F) :
    A.mulVecLin.dualMap ((Pi.basisFun F I).toDual x) = (Pi.basisFun F I).toDual y ↔
      ∀ k, (∑ j, A j k * x j) = y k := by
  have eq (k : I) :
      A.mulVecLin.dualMap ((Pi.basisFun F I).toDual x) ((Pi.basisFun F I) k) =
        ∑ j, A j k * x j := by
    change (Pi.basisFun F I).toDual x (A.mulVecLin ((Pi.basisFun F I) k)) = _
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

variable (a : PointBoard) (k : Heavy a.A a.w a.u) (g : Main a.D)
    (v w : (globalHeavy a.D).V k)

theorem act_iff :
    ((globalHeavy a.D).action k).act g v = w ↔
      ModelPlay.actionTest ((a.localChart k).matrix (a.localElement k g)).val w v v .act := by
  let L := (globalHeavy a.D).action k
  have e : L.act g v = w ↔ L.act g⁻¹ w = v := by
    constructor
    · rintro rfl
      rw [← L.act_mul,mul_inv_cancel,L.act_one]
    intro h
    rw [← h,← L.act_mul,inv_mul_cancel,L.act_one]
  refine e.trans ?_
  dsimp only [L]
  rw [a.forward k g]
  exact funext_iff

theorem form_iff :
    (((globalHeavy a.D).action k).act g⁻¹).dualMap (a.dualName k v) = a.dualName k w ↔
      ModelPlay.actionTest ((a.localChart k).matrix (a.localElement k g)).val v w w .dual := by
  rw [a.forward k g]
  exact Letters.dualImage _ v w

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
