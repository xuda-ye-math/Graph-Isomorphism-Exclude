module

public import Isomorphism.LogSquared.LinearRAM.Packet

@[expose] public section

/-! # The physical input and answer at an included auxiliary job -/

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

variable (inc : (GI.LogSquared.Wide.Principal.packets x.F l x.hd).Inclusion N.X)

structure Matches : Prop where
  input : ∀ v, E.input (inc.place v) = true :: false :: (packet v).input
  output : ∀ v y, E.output (inc.place v) y = (packet v).output (cast (inc.result v) y)

variable {Y : Type} {good : Y → Prop} {mass : ℕ}
    (p : (networkTree N h).B.Port (.inl z) Y good mass)
local notation "supply" => x.supply P f e

def replyAt : Y := cast p.result ((go p.child).run supply)

theorem reply_good (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    good (replyAt N h P f e z p) :=
  p.sound _ (network_good N h P e hf _)

def auxValue (v : N.X.Job) : N.X.Reply v :=
  ((networkTree N h).program.execute (.inr v)).run supply

theorem auxAnswer (v : N.X.Job) :
    answerAt N h E P f e (.inr v) = E.output v (auxValue N h P f e v) := rfl

theorem encoded (yes : Matches N E inc) (v) :
    (true :: (encoding N h E).wire.input (.inr (inc.place v)),
      answerAt N h E P f e (.inr (inc.place v))) =
    (true :: true :: true :: false :: (packet v).input,
      (packet v).output (cast (inc.result v) (auxValue N h P f e (inc.place v)))) := by
  rw [auxAnswer,yes.output,← yes.input]
  rfl

end GI.LogSquared.Wide.Wire.LinearPlay
end
