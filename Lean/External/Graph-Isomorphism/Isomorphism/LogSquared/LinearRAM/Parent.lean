module

public import Isomorphism.LogSquared.WideRAM.Saved
public import Isomorphism.LogSquared.LinearRAM.Schedule

@[expose] public section

/-! # The caller packet suffices to recover the parent in any leaf context -/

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


open LivePlay
variable {ι : Type} {C : ι → Contracts} {y : ι → Wire.Job}

abbrev degrees (y : ι → Wire.Job) := fun t => (y t).d
abbrev saved (y : ι → Wire.Job) := fun t => (y t).saved

theorem parent {p : α → LivePlay.Site (degrees y) C} (h : RawPlay.Read Γ p (saved y)) :
    Job.Reads Γ (fun i => y (p i).i) := by
  have eq (i) : (p i).v.x.d = (y (p i).i).d := (LivePlay.live (p i)).1
  exact Job.read_saved (y := fun i => y (p i).i) (h.data.scale.congr (fun i => congrArg (fun d => (Scales.mk d).P) (eq i)))
    (h.data.header.given.degree.congr eq) h.data.header.saved

end GI.LogSquared.Wide.Wire.LinearPlay
end
