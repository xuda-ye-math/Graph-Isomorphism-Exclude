module

public import Isomorphism.LogSquared.TowerRAM.CellAttach

@[expose] public section

/-! # The active affine input and its actual orbit grid -/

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

structure Grid (t : Setup) where
  g : Internal t.d
  H : Frame g
  hs : Mixed.Source t.y.frame H
  hg : g.measure ≤ Track.Cost.extent t.j t.e ^ 10
  hwid : ShortClass.degreePower + 1 ≤ t.e
  q : Item H t.hd
  ha : ¬ q.task.topOnly H
  z : q.task.leaf.job.Seed
  hn : ¬ GI.Vector.Affine.Principal q.task.leaf.frame.action q.task.leaf.job.f

namespace Grid
variable {t : Setup} (u : Grid t)

abbrev nodes := u.q.task.OrbitRows u.H u.z
abbrev gamma := u.q.task.gamma u.H
abbrev choice (i : u.nodes) := GI.LogSquared.Affine.select u.z (u.z.orbitRep u.gamma i) t.main
abbrev cells := OrbitCell.fill u.q u.ha t.main u.hs u.hwid u.z u.hn u.hg
  t.A t.C t.hw t.hu t.fee t.r t.he t.hf t.weak (Cell.leaf t)

abbrev task (i j : u.nodes) :=
  OrbitCell.question u.q u.ha t.main u.hs u.hwid u.z u.hn i (u.choice i) u.hg
    t.A t.C t.hw t.hu t.fee t.r t.he t.hf t.weak (Cell.leaf t) j

theorem origin : Chief.FromCover u.q.task.leaf.frame (Track.Cost.extent t.j t.e ^ 130) := by
  obtain ⟨l,hl,H,h⟩ := Equations.source u.q
  exact ⟨l,hl.trans (VectorRoute.single u.hg),H,h⟩

end Grid

end GI.LogSquared.Wide.Wire.TowerPlay
end
