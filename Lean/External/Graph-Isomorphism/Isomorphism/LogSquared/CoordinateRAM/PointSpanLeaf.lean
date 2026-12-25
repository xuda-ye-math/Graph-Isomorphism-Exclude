module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanService

@[expose] public section

/-! # Read an individual product reply before assembling its branch -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.LogSquared.Positions.Mixed
namespace BranchPlan

variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {l : ∀ i, Reached (d i)}

variable {u : ∀ i, Stored (d i)} (w : ∀ i, ProductWork (u i))

attribute [local instance] Atlas.rightModule Atlas.rightTower

theorem restoreOne (g : ∀ i, (l i).Batch)
    (hr : Word Γ (fun i => Solvable.reply (l i).productAct
      ((l i).productAt (u i) (w i).solver (g i)).answer)) :
    Word Γ (fun i => Solvable.reply ((l i).batchAct.comp (l i).fromCore)
      ((l i).restored (u i) (w i).solver ((g i).val * (l i).spanMove)).answer) :=
  hr.congr fun i => ((l i).readRestored (u i) (w i).solver (g i)).symm

end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
