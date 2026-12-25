module

public import Isomorphism.LogSquared.CarrierRAM.Capacity
public import Isomorphism.LogSquared.GuardRAM.Reach

@[expose] public section

/-! # An evaluated size bound for every wire in the real task tree -/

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
open VectorEntry.Carrier
abbrev carrier : AuxWire (N).X :=
  fixed main cov pol B r A D a b x h (VectorEntry.Carrier.wire x.F depth)

theorem storage {K : ℕ} (hk : space (Cost.extent x.j depth) ≤ K)
    (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (z : (N).X.Job) (hz : Used N h P f e (.inr z)) :
    ((carrier main cov pol B r A D a b x h).input z).length + 1 ≤ K ∧
    (answerAt N h (carrier main cov pol B r A D a b x h) P f e (.inr z)).length ≤ K := by
  let U := networkTree N h
  let g := U.program.recall (.inr z)
  let m := x.supply (u := Early.sources depth CompactPlay.width) P f e
  have eligible := actual_extra main cov pol B r A D a b P f e x h
    (VectorEntry.Carrier.wire x.F depth) hf z hz
  have good : (N).X.Good z (((N).extra z g).body.run m) := by
    have hh := network_good N h P e hf (.inr z)
    erw [(networkTree N h).program.unfold_execute (.inr z)] at hh
    exact hh
  unfold answerAt
  unfold GI.Quartic.OrdinaryRAM.Wire.result
  erw [(networkTree N h).program.unfold_execute (.inr z)]
  refine VectorEntry.Carrier.bounds (R := x.F) (e := depth) (hd := x.hd)
    z (((N).extra z g).body.run m) hk ?_
  dsimp only [netAt,networks,Top.allFrames,Top.search,Top.threshold,Top.synchronized,
    Top.recursive,Top.matched,Top.staged,Top.assemble]
  apply at_stage <;> assumption

theorem capacity {y : α → Wire.Job} (read : Job.Reads Γ y) :
    ∃ K : α → ℕ, Num Γ K ∧ ∀ t, space (Cost.extent (y t).j depth) ≤ K t := by
  obtain ⟨C,k,h⟩ := space_poly
  have hm : Num Γ (fun t => (y t).j.measure) := (Num.const Γ 16).add read.packet.length
  have hx := Cap.fixed_power ((read.degree.add (Num.const Γ 2)).mul hm) (Track.Child.sizePower depth)
  exact ⟨_,(Num.const Γ C).mul (Cap.fixed_power (hx.add (Num.const Γ 1)) k),fun _ => h _⟩

end GI.LogSquared.Wide.Wire.LinearPlay
end
