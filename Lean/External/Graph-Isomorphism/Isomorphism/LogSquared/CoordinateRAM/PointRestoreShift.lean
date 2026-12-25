module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestorePull

@[expose] public section

/-! # Use the full inverse trial tail on the shifted target -/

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

variable {x : α → PointBoard} {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)



abbrev back (i : α) (g : branch (z i)) := sectionMap (x i) (g.val * (z i).rep)⁻¹

theorem backTable (hm : Num Γ (fun i => (x i).points.length))
    (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i)))
    (g : ∀ i, branch (z i)) (hg : Scan.Table Γ (fun i => perm z i (g i))) :
    Scan.Table Γ (fun i => (x i).fullAction (back z i (g i))) := by
  have hr := (Pullback.parts (fun i => (x i).stabilizerAction) z hm hz).2
  apply Word.congr ((hg.mul hr hm).inv hm)
  intro i
  change _ = (Codec.permutation _).put ((x i).stabilizerAction ((g i).val * (z i).rep)⁻¹)
  rw [map_inv,map_mul]
  rfl

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
