module

public import Isomorphism.LogSquared.LiveRAM.Contracts

@[expose] public section

/-! # Both affine source frames satisfy the internal interval test -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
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

theorem original (q : Item z.frame x.hd)
    (hq : RawRemaining.direct (ht := z.exact) (.affine q) ∈ asked N h P f e z) :
    Inside (asInput z) q :=
  Pieces.inside (N.fee z) (legs N h z) _ _ hq

theorem doubled (v : GeneratorCoset z.frame.Fiber)
    (q : Item (z.frame.originalFrame v) x.hd)
    (hq : RawRemaining.double v (.affine q) ∈ asked N h P f e z) :
    Inside ((asInput z).double v) q :=
  Pieces.inside (N.fee z) (legs N h z) _ _ hq

end GI.LogSquared.Wide.Wire.LivePlay
end
