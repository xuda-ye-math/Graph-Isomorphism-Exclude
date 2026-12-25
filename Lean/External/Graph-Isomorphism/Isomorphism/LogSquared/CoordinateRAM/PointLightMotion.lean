module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightTransfer

@[expose] public section

/-! # Apply the original action between expansion and contraction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

open GI.RAM.ShortRead GI.Position.Equalizer GI.Position.WreathAction EqualizerRAM
variable {q : α → LightCall}

open GI.FiniteAlgebra.ExtensionRows PointBoard.Correction
attribute [local instance] ground small fullTower smallTower

abbrev lift (g : c.node.A.ambient) := c.a.D.lifted.included c.cut.field g

theorem lift_apply (g : c.node.A.ambient) (v : c.U) :
    ((c.node.D.action.act g v : c.U)).val =
      (Reached.space c.u).action.act (c.lift g) v.val := rfl

namespace Physical
variable (h : Physical Γ q)
include h

theorem act (g : ∀ i, (q i).node.A.ambient) (v : ∀ i, (q i).U)
    (hg : Scan.Table Γ (fun i => (q i).root.tail (g i)))
    (hv : Word Γ (fun i => (q i).root.row (v i))) :
    Word Γ (fun i => (q i).root.row ((q i).node.D.action.act (g i) (v i))) := by
  have a : Scan.Table Γ (fun i => (q i).a.fullAction ((q i).lift (g i))) :=
    Word.congr hg fun i => congrArg (Codec.permutation _).put
      (DFunLike.congr_fun (q i).tail_eq (g i))
  apply h.contract
  exact (h.move _ a (fun i => (v i).val) (h.expand v hv)).congr
    fun i => congrArg (q i).vector ((q i).lift_apply _ _).symm

end Physical
end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
