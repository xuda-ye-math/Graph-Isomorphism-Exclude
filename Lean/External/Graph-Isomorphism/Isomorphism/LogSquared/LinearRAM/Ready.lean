module

public import Isomorphism.LogSquared.LinearRAM.Validity
public import Isomorphism.LogSquared.RecoveryRAM.Read

@[expose] public section

/-! # The parent packet and valid table supplier at every active affine site -/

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

include hf in
theorem ready {C : ι → Contracts} {p : α → LivePlay.Site (degrees y) C}
    (data : RawPlay.Read Γ p (saved y)) :
    RecoveryPlay.Desk Γ (fun i => (office) (p i).i) where
  degree := (parent data).degree
  scale := (parent data).scale
  saved := (parent data).packet
  valid i := rootGood (netAt (networks main cov pol B r A D a b) _ (h (p i).i))
    (h (p i).i) (E (p i).i) P f e (Early.ready (y (p i).i).F A D breadth le_rfl)
    (Hierarchy.atOrigin (Cost.workFee (y (p i).i).j b) main CompactPlay.order r
      (y (p i).i).hd (pay b (y (p i).i))) (Cost.workFee (y (p i).i).j b) hf
  tables := in_leaf (y := y) main cov pol B r A D a b h E P f e hf data

end GI.LogSquared.Wide.Wire.LinearPlay
end
