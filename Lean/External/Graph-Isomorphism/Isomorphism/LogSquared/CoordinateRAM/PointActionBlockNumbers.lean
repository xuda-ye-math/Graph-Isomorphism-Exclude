module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionBlockPrefix

@[expose] public section

/-! # Convert the known board position to and from the block address -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open PointBoard.RosterRead PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (a : ∀ b, Block (y b) (i b))

theorem blockNumbers :
    Known Γ (fun b => ambientBoard (y b) (i b)) (fun b => siteOf (y b) (i b) (a b)) ↔
      Spectral.At Γ (fun b => addresses (y b) (i b)) a := by
  constructor
  · intro t
    choose j hj using fun b => List.mem_iff_get.mp
      ((Blocks.order (frame (y b) (i b))).full (a b))
    refine ⟨j,Num.congr t ?_,hj⟩
    intro b
    exact (congrArg (fun x => ((ambientBoard (y b) (i b)).numberAt
      (siteOf (y b) (i b) x)).val) (hj b).symm).trans (boardIndex _ _ (j b))
  rintro ⟨j,hj,he⟩
  apply hj.congr
  intro b
  exact (boardIndex (y b) (i b) (j b)).symm.trans (congrArg
    (fun x => ((ambientBoard (y b) (i b)).numberAt (siteOf (y b) (i b) x)).val) (he b))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
