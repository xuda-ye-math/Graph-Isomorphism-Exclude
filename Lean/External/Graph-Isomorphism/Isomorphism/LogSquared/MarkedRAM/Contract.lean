module

public import Isomorphism.LogSquared.LinearRAM.Ready
public import Isomorphism.LogSquared.MarkedRAM.Second
public import Isomorphism.LogSquared.TowerRAM.Panel

@[expose] public section

/-! # The observable record of a marked comparison at an ordered leaf -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LinearPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.LogSquared.Wide.Principal (Schedule)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track
open LivePlay
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track CompactPlay


open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Vector.Affine (Principal)
open TowerPlay

abbrev branch (u : StageInput) (q : Item u.F u.hd) (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (ord : q.task.Ordered) (ha : ¬ q.task.topOnly u.F) : ShortPerfect.Source :=
  ⟨⟨u,q,ord,ha⟩,z,hn⟩

def record (main : GI.CFSG) (p : Sweep.Port) (u : ShortPerfect.Source)
    (ht : p.d = u.s.x.d) (a : u.s.q.Reply) (s : Script) : Prop :=
  ∃ (v : u.Grid) (l : Script) (y : GI.Tables.Answer u.top.range),
    Panel.Result p u v ht main depth l y ∧
    let t : MarkedChart.Source := ⟨u,main,v,y⟩
    ∃ c : t.ChartAnswer, a = t.result c ∧ s = l ++ t.lastLog c

def perfectAt (main : GI.CFSG) (p : Sweep.Port) (u : StageInput) (q : Item u.F u.hd)
    (z : q.task.leaf.job.Seed) (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (a : q.Reply) (s : Script) : Prop :=
  ∀ (ord : q.task.Ordered) (ha : ¬ q.task.topOnly u.F) (ht : p.d = u.d),
    record main p (branch u q z hn ord ha) ht a s

def preliminary (main : GI.CFSG) (p : Sweep.Port) : Contracts :=
  ⟨fun _ _ _ _ _ _ => True, fun _ _ _ _ _ _ => True, perfectAt main p⟩

end GI.LogSquared.Wide.Wire.LinearPlay
end
