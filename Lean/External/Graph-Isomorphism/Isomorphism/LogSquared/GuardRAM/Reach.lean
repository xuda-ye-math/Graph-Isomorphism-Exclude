module

public import Isomorphism.LogSquared.GuardRAM.Rows

@[expose] public section

/-! # All actual auxiliary inputs are admissible -/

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
local notation "safe" => allowed main cov pol B r A D a b x h

variable (T : AuxWire (VectorEntry.extra x.F depth))
    (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))

include T hf

theorem valid_at (t : Node N h) (ht : Used N h P f e t) :
    anchor N h safe t := by
  induction ht with
  | root => exact x.point
  | @next t ht w hw ih =>
    change x.OrdinaryAt depth ⊕ (N).X.Job at t
    cases t with
    | inl v =>
      change w ∈ (asked N h P f e v).flatMap
        (fun q => (Job.legs N h v q).visits (x.supply P f e)) at hw
      obtain ⟨q,hq,hit⟩ := List.mem_flatMap.mp hw
      have step := ordinary_steps main cov pol B r A D a b x h v P f e T hf
      exact along_inner N h P f e v safe ih step q hq w hit
    | inr v => exact allowed_extra main cov pol B r A D a b P f e x h hf v ht ih w hw

theorem actual_extra (t : (N).X.Job) (ht : Used N h P f e (.inr t)) : safe t :=
  valid_at main cov pol B r A D a b P f e x h T hf _ ht

theorem all_extra :
    AlongExtra N h P f e (allJobs main cov pol B r A D a b x h) := by
  intro v hv _ w hw
  have h₁ := valid_at main cov pol B r A D a b P f e x h T hf _ (.next hv w hw)
  generalize (networkTree N h).B.next (.inr v) w = dest at h₁ ⊢
  change x.OrdinaryAt depth ⊕ (N).X.Job at dest
  rcases dest with y | (q|q|q)
  · exact h₁
  all_goals exact True.intro

end GI.LogSquared.Wide.Wire.LinearPlay
end
