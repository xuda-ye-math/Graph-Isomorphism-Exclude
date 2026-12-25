module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightExpanded

@[expose] public section

/-! # Transfer vectors through the retained space in both directions -/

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

namespace Physical
variable (h : Physical Γ q)
include h

theorem expand (v : ∀ i, (q i).U) (hv : Word Γ (fun i => (q i).root.row (v i))) :
    Word Γ (fun i => (q i).vector (v i).val) :=
  Nonunit.push (fun i => (q i).inclusion) (fun i => (q i).frame) (fun i => (q i).narrow)
    h.field.prime h.ambientWidth (h.count.mul h.field.size) h.expanded v
    (hv.congr fun i => (q i).row_eq (v i))

theorem contract (v : ∀ i, (q i).U) (hv : Word Γ (fun i => (q i).vector (v i).val)) :
    Word Γ (fun i => (q i).root.row (v i)) :=
  (Nonunit.pull (fun i => (q i).inclusion) (fun i => (q i).frame) (fun i => (q i).narrow)
    h.field.prime h.ambientWidth (h.count.mul h.field.size) h.expanded
    (fun _ => Subtype.val_injective) v hv).congr fun i => ((q i).row_eq (v i)).symm

theorem move (g : ∀ i, (q i).a.D.lifted.ambient)
    (hg : Scan.Table Γ (fun i => (q i).a.fullAction (g i)))
    (v : ∀ i, (q i).u.V) (hv : Word Γ (fun i => (q i).vector (v i))) :
    Word Γ (fun i => (q i).vector ((Reached.space (q i).u).action.act (g i) (v i))) :=
  h.actions (e := id) ⟨id,fun _ _ => rfl⟩ g hg v hv

end Physical
end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
