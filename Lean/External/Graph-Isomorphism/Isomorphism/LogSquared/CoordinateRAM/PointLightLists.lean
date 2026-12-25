module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightPromote

@[expose] public section

/-! # Write the compressed generator lists of the issued light calls -/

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

variable (h : CutRow.ScanCut Γ (fun i => (q i).cut))
    (u : CutRow.Colors Γ (fun i => (q i).a))
include h u

theorem actual : PermList Γ (fun i => (q i).node.R.actual.map (q i).root.act) := by
  have k := slots (q := q) h.toDisplay u
  exact (promotedActual (q := q) h.names.toLengths k).list
    (fun i => (q i).node.R.actual)
    (h.compressedActual (fun i => (q i).d.layout))

theorem ambient (t : CoverTests Γ (fun i => (q i).a))
    (g : PermList Γ (fun i => ((q i).a.D.presentation (q i).d.layout (q i).a.s).ambient.map
      (q i).a.fullAction)) :
    PermList Γ (fun i => (q i).node.R.ambient.map (q i).root.amb) := by
  have k := slots (q := q) h.toDisplay u
  exact (promotedAmbient (q := q) h.names.toLengths k).list
    (fun i => (q i).node.R.ambient)
    (CutRow.Display.compressedAmbient (b := fun i => (q i).cut)
      (fun i => (q i).d.layout) h.toDisplay u t g)

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
