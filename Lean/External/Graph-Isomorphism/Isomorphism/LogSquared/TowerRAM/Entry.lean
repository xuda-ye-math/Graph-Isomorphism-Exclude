module

public import Isomorphism.LogSquared.TowerRAM.Grid

@[expose] public section

/-! # A cell instance on the actual reduced permutation generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.Faithful.Ordinary.Frame.Mixed
open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
open GI.LogSquared.Affine (Marker)

namespace Grid
variable {t : Setup} (u : Grid t) (i j : u.nodes)


abbrev numbered := Marker.input u.gamma i (u.choice i) u.q.task.leaf.simple u.hn
abbrev frame := Marker.frame u.gamma i (u.choice i) u.q.task.leaf.simple u.hn
abbrev equation := Marker.job u.gamma i (u.choice i) u.q.task.leaf.simple u.hn j

def view : Affine.Descent.View (u.frame i) (u.numbered i).action where
  e := Equiv.refl _
  points := List.map_id _
  action := by
    intro a y
    change ((RightAction.ofPerm (Marker.stabilizerImage u.gamma i (u.choice i)).subtype).toPerm a) y =
      a.val y
    rw [RightAction.toPerm_ofPerm]
    rfl

def entry : Cell t where
  p := _
  s := Marker.width u.gamma i (u.choice i)
  n := Track.Cost.extent t.j t.e ^ 130
  M := u.frame i
  x := u.equation i j
  T := u.numbered i
  gens := by dsimp only [numbered,frame,Marker.input,Marker.frame,id]
  view := u.view i
  bounds := OrbitCell.bounds u.q u.ha u.hs u.hwid u.z u.hn i (u.choice i) u.hg
  small := le_rfl
  width := OrbitCell.local_size u.q u.ha u.hs u.z u.hn i (u.choice i)
  origin := Marker.origin u.gamma i (u.choice i) u.q.task.leaf.simple u.hn u.origin
  simple := Marker.frame_simple u.gamma i (u.choice i) u.q.task.leaf.simple u.hn
  positive := Marker.frame_positive u.gamma i (u.choice i) u.q.task.leaf.simple u.hn

end Grid

end GI.LogSquared.Wide.Wire.TowerPlay
end
