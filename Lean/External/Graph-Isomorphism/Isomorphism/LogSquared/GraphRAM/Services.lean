module

public import Isomorphism.LogSquared.LinearRAM.Reduced
public import Isomorphism.LogSquared.GraphRAM.Clean

@[expose] public section

/-! # Sharing the faithful program with the three explicit action tags

Each trace refers to the actual response function. This is important for the
choice of a cut, since equal transporters may have different binary encodings.
-/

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

theorem traversal (t : ℕ) (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (render : RecoveryPlay.Renders) (run : AfterTop main cov pol B r A D a b P f e) :
    Job.Traversable (Wire.family net rfl Top.fits t) P f e := by
  apply Job.traverse_of_hard rfl Top.fits (resumeAt net) t _ (fun _ => rfl) hf
  apply hard_of_nodes net
  apply nodes_of_scripts net hf
  apply scripts_of_players net hf
  apply players_of_inner net hf
  apply inner_of_seeds net hf
  apply seeds_of_comparison net hf
  apply CompactPlay.comparisons main cov pol B r A D a b P f e hf
  exact LivePlay.concrete main cov pol B r A D a b P f e
    (services main cov pol B r A D a b P f e hf
      (connect main cov pol B r A D a b P f e
        (pending main cov pol B r A D a b P f e hf render run)))

theorem visible (t : ℕ) (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (render : RecoveryPlay.Renders) (run : AfterTop main cov pol B r A D a b P f e) :
    WholeJob.Visible (Wire.family net rfl Top.fits t) P f e :=
  Job.outer _ _ _ _ (traversal main cov pol B r A D a b P f e t hf render run)

theorem shared (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (render : RecoveryPlay.Renders) (proj : Projector P 41)
    (port : FaithfulPort f 41) (run : AfterTop main cov pol B r A D a b P f e) :
    (∃ p x y, FullBound p x y ∧ LogSquared.Measured p x y) ∧ Explicit.Uniform :=
  ⟨GraphRAM.joint main.factors port hf,
    explicit_actions (k := 38) _ P f e main hf proj port
      (visible main cov pol B r A D a b P f e 0 hf render run)⟩

end GI.LogSquared.Wide.Wire.LinearPlay
end
