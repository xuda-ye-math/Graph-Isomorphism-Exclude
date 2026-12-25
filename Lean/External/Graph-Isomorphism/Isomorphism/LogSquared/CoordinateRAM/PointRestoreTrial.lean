module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreStep

@[expose] public section

/-! # Recover the kernel list in the exact order required by the trial -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


open GI.RAM.ShortRead

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)


theorem trialKernel (p : JobTape.PreparedRow Γ x r)
    (c : CoverTests Γ x)
    (s : Display (fun i => vecCode (x i)) (fun i => formCode (x i)) r Γ)
    (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i))) :
    PermList Γ (fun i => (kernelRows (x i) (r := r i) (z i)).map (perm z i)) := by
  refine kernel_from_cuts z p.tests p.room p.bound s.count ?_
  intro β Δ e inc I _ mask j hj
  exact Display.trial z s p.tests (CutRow.marks c) hz inc I mask j hj

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
