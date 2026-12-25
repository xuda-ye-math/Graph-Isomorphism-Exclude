module

public import Isomorphism.LogSquared.LinearRAM.Wire

@[expose] public section

/-! # Prefix tags distinguish the three auxiliary families -/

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
universe i
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z


universe j
def join {X : Tariff.Auxiliary.{i}} {Y : Tariff.Auxiliary.{j}}
    (a : AuxWire X) (b : AuxWire Y) : AuxWire (X.sum Y) where
  input
    | .inl v => false :: a.input v
    | .inr v => true :: b.input v
  output
    | .inl v => a.output v
    | .inr v => b.output v

variable {d : ℕ} {g : Internal d} (R : Frame g) (L : ℕ) (hd : 5 ≤ d)
    {X : Tariff.Auxiliary.{i}} (mark : AuxWire (Active.packets R L hd)) (aux : AuxWire X)

def envelope : AuxWire (Stages.jobs R L hd X) :=
  join mark (join (packetsWire R L hd) aux)

theorem linear_input (v : GI.LogSquared.Wide.Principal.Packet R L hd) :
    (envelope R L hd mark aux).input (Stages.linear.place v) =
      true :: false :: (packet v).input := rfl

theorem linear_output (v : GI.LogSquared.Wide.Principal.Packet R L hd)
    (y : (Stages.jobs R L hd X).Reply (Stages.linear.place v)) :
    (envelope R L hd mark aux).output (Stages.linear.place v) y =
      (packet v).output (cast ((Stages.linear (X := X)).result v) y) := rfl

end GI.LogSquared.Wide.Wire.LinearPlay
end
