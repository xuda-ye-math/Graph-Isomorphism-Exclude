module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightPhysical
public import Isomorphism.LogSquared.CoordinateRAM.PointReachedSuccess

@[expose] public section

/-! # Expand the cyclic rows with the same prime basis as the linear solver -/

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

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Physical Δ (q ∘ e) :=
  ⟨h.board.pull inc,BranchPlan.Visible.pull (fun i => (q i).l) h.reached inc,
    Arithmetic.pull (fun i => (q i).s) h.arithmetic inc,
    Seeds.pull (fun i => (q i).s) h.seeds inc,Acts.pull (fun i => (q i).s) h.actions inc⟩

theorem expanded : Word Γ (fun i => (q i).bundle ((q i).rows.gens.map (q i).inclusion)) := by
  let b := fun i => (q i).s.field
  let a := fun i => (q i).s.basis
  let S := fun i => (q i).rs.get
  have d : NativeEntries b a Γ S :=
    LightRAM.FieldFirst.getValues a h.field h.dim (fun i => (q i).rs) h.cyclic
  apply (rowWord b a h.count h.dim h.field.size S (digits b a h.field S d)).congr
  intro i
  rw [(q i).expanded]
  dsimp only [S,bundle,frame,b,a]
  rw [expandedBasis,Coordinates.readBasis_eq,Coordinates.readBasis_eq,tower_tests,List.map_get_finRange]
  rfl

theorem ambientWidth : Num Γ (fun i => (q i).frame.tests.length) :=
  Nonunit.basis_width (fun i => tower (q i).s.field (q i).s.basis) (h.dim.mul h.field.size)

end Physical
end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
