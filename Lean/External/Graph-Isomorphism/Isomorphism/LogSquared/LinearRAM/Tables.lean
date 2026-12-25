module

public import Isomorphism.LogSquared.LinearRAM.Installed
public import Isomorphism.LogSquared.LinearRAM.Parent

@[expose] public section

/-! # Root table replay inside an arbitrary principal leaf context -/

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

include hf

theorem at_parent {Γ : Formula.Context ι} (read : Job.Reads Γ y) :
    Sweep.TablesPlay Γ (office) :=
  TablesRun.installed_tables (y := y) A D a CompactPlay.order breadth le_rfl
    (fun i => Cost.workFee (y i).j b) (fun i => pay b (y i))
    (comparison r a b B.fee) (frequency r)
    (fun i => netAt (networks main cov pol B r A D a b) (y i) (h i))
    h E P f e read hf

theorem in_leaf {C : ι → Contracts} {p : α → LivePlay.Site (degrees y) C}
    (data : RawPlay.Read Γ p (saved y)) :
    Sweep.TablesPlay Γ (fun i => (office) (p i).i) :=
  at_parent (y := fun i => y (p i).i) main cov pol B r A D a b
    (fun i => h (p i).i) (fun i => E (p i).i) P f e hf (parent data)

end GI.LogSquared.Wide.Wire.LinearPlay
end
