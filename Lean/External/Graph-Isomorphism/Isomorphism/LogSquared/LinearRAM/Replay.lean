module

public import Isomorphism.LogSquared.PrincipalRAM.Player
public import Isomorphism.LogSquared.LinearRAM.Tables

@[expose] public section

/-! # Uniform replay at the principal affine branch -/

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

    {ι : Type} {y : ι → Wire.Job}
    (h : ∀ t, Stair.Hard (y t).F (y t).hd (Top.policy A D))
    (E : ∀ t, AuxWire (netAt (networks main cov pol B r A D a b) (y t) (h t)).X)
    (P : Projections (Top.policy A D) CompactPlay.width) (f : Responses) (e : ℕ)
    (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
local notation "office" => fun t => root main cov pol B r A D a b (y t) (h t) (E t) P f e

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

include hf in
theorem vectors {C : ι → Contracts}
    (eq : ∀ i, (C i).linear = ShortPrincipal.atPort ((office) i)) :
    LivePlay.Vectors (degrees y) C (saved y) := by
  intro β Δ p data ha v hv _ _ row _ ok
  apply ShortPrincipal.play data ha v hv row (fun i => (office) (p i).i)
    (in_leaf (y := y) main cov pol B r A D a b h E P f e hf data)
  intro i
  rw [← eq]
  exact ok i

end GI.LogSquared.Wide.Wire.LinearPlay
end
