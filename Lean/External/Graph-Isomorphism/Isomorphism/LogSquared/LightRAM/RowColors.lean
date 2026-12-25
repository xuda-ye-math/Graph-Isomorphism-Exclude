module

public import Isomorphism.LogSquared.LightRAM.RowChild

@[expose] public section

/-! # Transfer flags and color classes in the order of the retained positions -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite
open GI.Position.Batches.Context.Corrections

attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

attribute [local instance] RowCut.subModule RowCut.subTower
attribute [local instance] RowCut.slotModule RowCut.slotTower
open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} {α : Type} {Γ : Formula.Context α} {u : α → Win}


open Mixed.Cover EqualizerRAM GI.RAM.First.Affine.Chart
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.LabelScheme GI.Tables

namespace Win

variable (w : Win) (q : w.b.taskType)
abbrev embed := Child.embed w.b.x.N.R w.b.roll w.b.i

theorem flags (j : Fin (board (w.child q).x).n) :
    flagged (w.child q).x j ↔ flagged w.b.x.x (w.embed j) := by
  unfold flagged
  rw [show (board w.b.x.x).slot (w.embed j) = _ from Child.slot_embed _ _ _ _]
  exact w.b.x.N.A.shrink_status _ _

theorem fibers (j k : Fin (board (w.child q).x).n) :
    Cover.aligned (w.child q).x j k ↔ Cover.aligned w.b.x.x (w.embed j) (w.embed k) := by
  unfold Cover.aligned
  rw [show (board w.b.x.x).slot (w.embed j) = _ from Child.slot_embed _ _ _ _,
      show (board w.b.x.x).slot (w.embed k) = _ from Child.slot_embed _ _ _ _]
  rfl

end Win

namespace Ready

theorem colors (h : Ready aux Γ u) (q : ∀ i, (u i).b.taskType) :
    Colors Γ (fun i => ((u i).child (q i)).x) := by
  let f := fun i => (u i).embed
  have t := Cover.listed (a := fun i => (u i).b.x.x) (h.surface.visible.colors.kept h.surface.shown)
  have s := Slots.ofWord (Γ := Γ) (f := f) (Shown.size h.surface.shown)
    (t.congr fun _ => (Child.code ..).symm)
  exact h.surface.visible.colors.select f s (fun i => (u i).flags (q i))
    (fun i => (u i).fibers (q i))

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
