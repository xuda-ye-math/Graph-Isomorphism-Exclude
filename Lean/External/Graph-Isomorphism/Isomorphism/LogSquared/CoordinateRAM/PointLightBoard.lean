module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightClasses
public import Isomorphism.LogSquared.CoordinateRAM.PointRosterAmbient
public import Isomorphism.LogSquared.CoordinateRAM.PointCutMembership
public import Isomorphism.LogSquared.CoordinateRAM.PointJobCaps

@[expose] public section

/-! # Carry exactly the original board tests needed for a light ticket -/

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

structure LightBoard (Γ : Formula.Context α) (x : α → PointBoard) : Prop where
  budget : LightBudget Γ x
  names : Names Γ x
  colors : CutRow.Colors Γ x
  same : CutRow.SameColors Γ x
  tests : CoverTests Γ x
  room : JobTape.HasRoom Γ x

namespace LightBoard
variable {x : α → PointBoard} (h : LightBoard Γ x)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    LightBoard Δ (x ∘ e) := by
  obtain ⟨m,hm,hb⟩ := h.room
  exact ⟨h.budget.pull inc,h.names.pull inc,h.colors.pull inc,CutRow.SameColors.pull h.same inc,
    h.tests.pull inc,⟨_,hm.weaken inc,fun i => hb (e i)⟩⟩

theorem moves [∀ i, Fintype (x i).I] {r : α → ℕ} (d : ∀ i, (x i).BranchPlan (r i)) :
    PermList Γ (fun i => ((x i).D.presentation (d i).layout (x i).s).ambient.map
      (x i).fullAction) :=
  RosterRead.ambient (x := x) (fun i => (d i).layout) h.tests h.colors h.same

end LightBoard
namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

open GI.RAM.ShortRead GI.Position.Equalizer GI.Position.WreathAction EqualizerRAM
variable {q : α → LightCall}

theorem scanned (h : LightBoard Γ (fun i => (q i).a))
    (v : BranchPlan.Visible (fun i => (q i).l) Γ) :
    CutRow.ScanCut Γ (fun i => (q i).cut) := by
  have b : CutRow.Display Γ (fun i => (q i).cut) :=
    ⟨h.names,h.names.lightPower h.room,v.gens,v.left⟩
  exact b.scanCut h.colors h.room

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
