module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightCoefficients

@[expose] public section

/-! # Combine the two endpoints and the full coefficient action at a reached ticket -/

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

attribute [local instance] endModule endTower
namespace Physical
variable (h : Physical Γ q)
include h

variable (p : PermList Γ (fun i => (q i).gens.map ((q i).l.allowedAction (q i).u)))
include p

theorem linear (m : Scan.Table Γ (fun i => (q i).a.fullAction (q i).i.2.val))
    (a : Scan.Table Γ (fun i => (q i).a.fullAction (q i).hit.start.m.val)) :
    LinearInputs Γ (fun i => (q i).root) := by
  refine ⟨h.field,h.count,h.testCount p,h.source m,h.target a,h.columns p,?_⟩
  intro β Δ e inc
  exact (h.pull inc).act

theorem initial (m : Scan.Table Γ (fun i => (q i).a.fullAction (q i).i.2.val))
    (a : Scan.Table Γ (fun i => (q i).a.fullAction (q i).hit.start.m.val)) :
    LightRAM.Root.Data Γ (fun i => (q i).root) :=
  inputs (q := q) h.board h.reached (h.linear p m a)

end Physical
end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
