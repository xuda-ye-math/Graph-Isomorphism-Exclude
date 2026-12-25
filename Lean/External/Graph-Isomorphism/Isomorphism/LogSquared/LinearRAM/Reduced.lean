module

public import Isomorphism.LogSquared.LinearRAM.AfterTop

@[expose] public section

/-! # Reducing uniform simulation to the marked orbit, auxiliary and coordinate obligations -/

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

variable {k : ℕ} (P : Projections (Top.policy A D) CompactPlay.width) (e t : ℕ)
    (solver : Direct (cutoff (params (Top.policy A D) CompactPlay.width e).domains))
local notation "callsAt" => driver main cov pol B r A D a b P e t solver

theorem reduced (render : RecoveryPlay.Renders) (proj : Projector P (k+1+1+1))
    (port : FaithfulPort callsAt (k+1+1+1))
    (run : AfterTop main cov pol B r A D a b P callsAt e) :
    Explicit.Uniform :=
  CompactPlay.installed main cov pol B r A D a b P e t solver proj port
    (LivePlay.concrete main cov pol B r A D a b P callsAt e
      (services main cov pol B r A D a b P callsAt e (responses_good _ P e solver)
        (connect main cov pol B r A D a b P callsAt e
          (pending main cov pol B r A D a b P callsAt e (responses_good _ P e solver) render run))))

end GI.LogSquared.Wide.Wire.LinearPlay
end
