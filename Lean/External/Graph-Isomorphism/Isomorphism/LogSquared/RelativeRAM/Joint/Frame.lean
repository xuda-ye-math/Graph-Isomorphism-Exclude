module

public import Isomorphism.LogSquared.RelativeRAM.Joint.Session

@[expose] public section

/-! # Presenting the active restriction without a single-parent assumption -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeJointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
namespace Task
variable (z : Task) (r : Rates)

abbrev problem (hn : z.y.n ≤ RelativeCascade.allowance z.x ^ 4) : Labelled.Problem where
  x := z.session r
  hd := (by decide : 1 ≤ 5).trans (z.p.hd.trans z.x.hk)
  H := z.link.J
  group := z.link.J.toGroup
  S := z.link.U
  n := z.labels.n
  m := z.labels.m
  k := z.u.degree
  u := z.labels.width
  ρ := z.u.extension.points z.labels.points
  σ := z.u.extension.parents z.labels.layer
  τ := z.motion
  P := z.u.extension.layer z.labels.layer
  i := z.u.origin
  A := z.labels.active
  z := z.u.extension.restriction z.labels.labels
  c := z.matrix
  B := z.limit
  area := z.area hn
  small := z.project.compact z.cells

end Task

namespace Visible
variable {z : α → Task} (v : Visible Γ z) (r : Rates)

theorem framed : Labelled.Known Γ (fun i => (z i).problem r (v.data.bound i)) := by
  have d := v.parsed
  have k : Num Γ (fun i => (z i).x.k) :=
    (v.data.origin.degree.add v.data.size).congr fun i => (z i).x.numbered.symm
  refine ⟨k,v.data.size.add d.points,d.points,d.clusters,v.data.degree,
    Num.const Γ 0,d.mode,Num.const Γ 0,
    Cap.fixed_power (RelativeCascade.visible v.data.origin) Joint.exponent,
    d.parent,d.mask,v.link.pointAction,v.motion,?_⟩
  intro β Δ e inc j k hj hk
  exact (v.pull inc).cell j k hj hk

end Visible

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
