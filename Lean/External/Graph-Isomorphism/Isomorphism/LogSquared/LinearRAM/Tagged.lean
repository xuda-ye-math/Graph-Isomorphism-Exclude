module

public import Isomorphism.LogSquared.LinearRAM.Network
public import Isomorphism.LogSquared.LinearRAM.Envelope

@[expose] public section

/-! # Encoding the linear track of the installed network -/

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

variable (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (B : Cyclic.Block)
    (r : GI.Tables.Rates) (A D : Monomial) (a b : ℕ)
    (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
local notation "N" => netAt (networks main cov pol B r A D a b) x h
local notation "R" => x.F
variable (mark : AuxWire (Active.packets x.F depth x.hd))
    (aux : AuxWire (VectorEntry.extra x.F depth))

def tagged : AuxWire (N).X := envelope R depth x.hd mark aux

theorem matches_tagged :
    Matches N (tagged main cov pol B r A D a b x h mark aux) Stages.linear :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

def retain (left : (Active.packets R depth x.hd).Job → Prop)
    (right : (VectorEntry.extra R depth).Job → Prop) : (N).X.Job → Prop :=
  Sum.elim left (Sum.elim (fun _ => True) right)

theorem retain_linear (left : (Active.packets R depth x.hd).Job → Prop)
    (right : (VectorEntry.extra R depth).Job → Prop)
    (v : GI.LogSquared.Wide.Principal.Packet R depth x.hd) :
    retain main cov pol B r A D a b x h left right (Stages.linear.place v) := True.intro

end GI.LogSquared.Wide.Wire.LinearPlay
end
