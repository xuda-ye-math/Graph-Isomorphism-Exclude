module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightPlane

@[expose] public section

/-! # Compute the cyclic source basis from the original group generators and the two seeds -/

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

structure Physical (Γ : Formula.Context α) (q : α → LightCall) : Prop where
  board : LightBoard Γ (fun i => (q i).a)
  reached : BranchPlan.Visible (fun i => (q i).l) Γ
  arithmetic : Arithmetic (fun i => (q i).s) Γ
  seeds : Seeds (fun i => (q i).s) Γ
  actions : Acts (fun i => (q i).s) Γ

namespace Physical
variable (h : Physical Γ q)
include h

theorem field : Nonunit.Visible Γ (p := fun i => (q i).a.p) (fun i => (q i).s.field) := by
  have f := h.arithmetic
  unfold Arithmetic at f
  exact f.2

theorem dim : Num Γ (fun i => (q i).s.n) := by
  have f := h.arithmetic
  unfold Arithmetic at f
  exact f.1

theorem left : Word Γ (fun i => (q i).vector (q i).u.left) := by
  have v := h.seeds
  unfold Seeds at v
  exact v.1

theorem right : Word Γ (fun i => (q i).vector (q i).u.right) := by
  have v := h.seeds
  unfold Seeds at v
  exact v.2

theorem cyclic : Word Γ (fun i => (q i).bundle (q i).rs) := by
  have t := h.board
  have z := StackGroups.generators (x := fun i => (q i).a) (r := fun i => (q i).r)
    (d := fun i => (q i).d) (l := fun i => (q i).l)
    h.reached t.names t.room t.tests t.colors t.same
  apply span (fun i => (q i).s) (fun i => leftGens (q i).l)
    (fun i => (q i).u.left) h.arithmetic
  unfold Cycle
  exact ⟨h.left,operators (fun i => (q i).s) h.actions t.names.toLengths.total _ z.left⟩

theorem count : Num Γ (fun i => (q i).rs.length) :=
  Elimination.count (cs := fun i => (q i).frame.tests) (xs := fun i => (q i).rs) h.cyclic

end Physical
end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
