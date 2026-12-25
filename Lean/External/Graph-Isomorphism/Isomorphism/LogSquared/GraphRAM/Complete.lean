module

public import Isomorphism.LogSquared.GraphRAM.Services
public import Isomorphism.LogSquared.CarrierRAM.Supply
public import Isomorphism.LogSquared.PartitionRAM.Install
public import Isomorphism.LogSquared.ProjectionRAM.Lift

@[expose] public section

/-! # Linking the three payload handlers and the single-position solver to the joint result -/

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

theorem from_packets {R : Lang.Program} {s : ℕ} (win : HJ.Strings R s)
    (render : RecoveryPlay.Renders)
    {P : Projections (Top.policy A D) CompactPlay.width} (pj : Projector P 43) (e : ℕ)
    (play : ∀ f : Responses, (∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) →
      Payloads main cov pol B r A D a b (charged pj) f e) :
    (∃ p u v, FullBound p u v ∧ LogSquared.Measured p u v) ∧ Nonempty (Explicit.Wire.Service 39) := by
  let F := Wire.family (networks main cov pol B r A D a b) rfl Top.fits 0
  apply PartitionRAM.install pj F e win main
  intro f hf
  exact traversal main cov pol B r A D a b (charged pj) f e 0 hf render
    (marked main cov pol B r A D a b (charged pj) f e hf render
      (auxiliary main cov pol B r A D a b (charged pj) f e hf (play f hf)))

theorem from_single {R : Lang.Program} {s : ℕ} (win : HJ.Strings R s)
    (render : RecoveryPlay.Renders)
    (p : GI.LogSquared.ProjectionRAM.Solver ((Top.policy A D).index + 6) 43)
    (e : ℕ)
    (play : ∀ (P : Projections (Top.policy A D) CompactPlay.width) (f : Responses),
      (∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) →
      Payloads main cov pol B r A D a b P f e) :
    (∃ p u v, FullBound p u v ∧ LogSquared.Measured p u v) ∧ Nonempty (Explicit.Wire.Service 39) := by
  obtain ⟨pj⟩ := GI.LogSquared.ProjectionRAM.Solver.install (c := Top.policy A D) p CompactPlay.width
  exact from_packets main cov pol B r A D a b win render pj e (play _)

end GI.LogSquared.Wide.Wire.LinearPlay
end
