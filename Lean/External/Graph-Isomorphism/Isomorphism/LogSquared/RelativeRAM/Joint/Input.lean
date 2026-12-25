module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Packet

@[expose] public section

/-! # The joint projection for a selected alternating factor -/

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

structure Task where
  p : RelativeRun.Problem
  y : Request p
  active : 1 < y.degree
  narrow : Tables.Fixed.Factor.ShortPower y.B y.U p.x.X.N
  c : Work.Chart p y

namespace Task
variable (z : Task)

abbrev x := z.p.x
abbrev u := Work.part z.p z.y
abbrev A := Work.aligned z.p z.y
abbrev D := Work.localScope z.p z.y
abbrev labels := (z.c.col z.p z.y z.active).labels
abbrev cells := Work.restricted z.p z.y

abbrev link : Preimage.Link :=
  ⟨z.x.k,z.x.s,z.labels.n,z.x.G,z.u.acting,z.u.pairs,z.x.R,z.D,z.u.extension,z.labels.points⟩

end Task

structure Visible (Γ : Formula.Context α) (z : α → Task) : Prop where
  data : RelativeFactorPlay.Data Γ (fun i => (z i).p) (fun i => (z i).y)

namespace Visible
variable {z : α → Task} (v : Visible Γ z)

include v

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Visible Δ (fun i => z (e i)) := ⟨v.data.pull inc⟩

theorem parsed : Parsed Γ (fun i => (z i).u) (fun i => (z i).labels) :=
  parse (v.data.packet (fun i => (z i).c) (fun i => (z i).active))

theorem link : Preimage.Known Γ (fun i => (z i).link) :=
  ⟨v.data.size,v.parsed.points,v.parsed.cols⟩

end Visible

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
