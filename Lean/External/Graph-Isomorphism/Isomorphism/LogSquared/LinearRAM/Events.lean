module

public import Isomorphism.LogSquared.LinearRAM.Schedule

@[expose] public section

/-! # External questions and single-child calls after clipping -/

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

variable {Y : Type} {good : Y → Prop} {guard : Prop} {mass eqns work calls : ℕ}
    (D : Fragment (ordinaryCalls N h z) Y good guard mass eqns work calls)
local notation "supply" => x.supply P f e

def Logged (s : Script) : Prop :=
  Keeps N h P f e z extra D ∧ Local.Reports (encoding N h E).wire (networkTree N h).program supply D s

def outside := events D.body supply (Local.outside (encoding N h E).wire supply)

theorem terminal (hv : D.visits supply = []) :
    Logged N h E P f e z extra D (outside N h E P f e z D) := by
  constructor
  · intro a ha
    rw [hv] at ha
    contradiction
  · unfold Local.Reports
    rw [hv]
    exact Local.Capture.external D.body

variable (p : (networkTree N h).B.Port (.inl z) Y good mass)

def nodeAt := (networkTree N h).B.next (.inl z) p.child

def ticket : Script :=
  [(true :: (encoding N h E).wire.input (nodeAt N h z p),(encoding N h E).wire.result (networkTree N h).program supply (nodeAt N h z p))]

theorem trimmed (post : Y → Y) (hp : ∀ y, good y → good (post y))
    (keep : anchor N h extra (nodeAt N h z p)) :
    Logged N h E P f e z extra (GI.LogSquared.Wide.Principal.Port.trim
      (guard := guard) go post hp p) (ticket N h E P f e z p) := by
  constructor
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact keep
  · simp only [Local.Reports,Local.Capture,GI.LogSquared.Wide.Principal.Port.trim,
      Query.requests_bind,Query.requests,List.append_nil]
    exact .child _

end GI.LogSquared.Wide.Wire.LinearPlay
end
