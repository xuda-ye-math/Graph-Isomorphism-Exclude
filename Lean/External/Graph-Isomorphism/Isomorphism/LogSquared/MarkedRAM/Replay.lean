module

public import Isomorphism.LogSquared.MarkedRAM.Contract
public import Isomorphism.LogSquared.MarkedRAM.Complete
public import Isomorphism.LogSquared.PerfectRAM.Leaf

@[expose] public section

/-! # Uniform play of the ordered marked branch -/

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
open TowerPlay

set_option maxHeartbeats 1050000 in
include hf in
theorem seeds {C : ι → Contracts} (render : RecoveryPlay.Renders)
    (eq : ∀ i, (C i).perfect = perfectAt main ((office) i)) :
    LivePlay.Seeds (degrees y) C (saved y) := by
  intro β Δ p data ha z hn given ok
  let u := fun i => ShortPerfect.source (p i) (ha i) (z i) (hn i)
  have k : Reading Δ (fun i => (office) (p i).i) u :=
    ⟨ready (y := y) main cov pol B r A D a b h E P f e hf data,
      ShortPerfect.fields data ha z hn given,fun i => (LivePlay.live (p i)).1.symm⟩
  have runs (i) : record main ((office) (p i).i) (u i) (k.eq i) (p i).a (p i).s := by
    have t := ok i
    rw [eq] at t
    exact t (p i).points (ha i) (k.eq i)
  choose v l ans panel c out log using runs
  apply (k.complete render main depth v l ans panel c).congr (fun i => (log i).symm)
  intro i
  unfold GI.LogSquared.Feedback.RawPlay.Call.output
  erw [out i]
  rfl

end GI.LogSquared.Wide.Wire.LinearPlay
end
