module

public import Isomorphism.LogSquared.GuardRAM.Network
public import Isomorphism.LogSquared.LocalRAM.Invariant

@[expose] public section

/-! # Semantic correctness discharges the guards on each actual visit -/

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

variable (P : Projections (Top.policy A D) CompactPlay.width) (f : Responses) (e : ℕ)
local notation "net" => networks main cov pol B r A D a b


variable (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
local notation "N" => netAt (networks main cov pol B r A D a b) x h
local notation "allow" => allowed main cov pol B r A D a b x h

theorem allowed_extra (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    AlongExtra N h P f e allow := by
  intro q _ hq
  let tree := networkTree N h
  let go := tree.program.recall (.inr q)
  have honest : VectorEntry.Honest go (x.supply P f e) :=
    ⟨supply_good hf,fun w => network_good N h P e hf (tree.B.next (.inr q) w)⟩
  exact admissible_step main cov pol B r A D a b x h q go hq _ honest

end GI.LogSquared.Wide.Wire.LinearPlay
end
