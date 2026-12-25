module

public import Isomorphism.LogSquared.GraphRAM.Transport
public import Isomorphism.LogSquared.InductionRAM.Linear

@[expose] public section

/-! # The charged vector solver leaves only the auxiliary program interfaces -/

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

open GI.Faithful.Window
open GI.LogSquared.PartitionRAM (charged)

theorem from_payloads {R : Lang.Program} {s : ℕ} (win : HJ.Strings R s)
    (render : RecoveryPlay.Renders)
    (e : ℕ)
    (play : ∀ (P : Projections (Top.policy A D) CompactPlay.width) (f : Responses),
      (∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) →
      Payloads main cov pol B r A D a b P f e) :
    (∃ p u v, FullBound p u v ∧ LogSquared.Measured p u v) ∧ Nonempty (Explicit.Wire.Service 39) := by
  exact from_linear main cov pol B r A D a b win render
    (fun K => ⟨CentralRAM.Survey.linear main 1 K cov pol render⟩) e play

end GI.LogSquared.Wide.Wire.LinearPlay
end
