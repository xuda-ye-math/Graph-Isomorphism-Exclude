module

public import Isomorphism.LogSquared.MarkedRAM.Cells
public import Isomorphism.LogSquared.MarkedRAM.Replay
public import Isomorphism.LogSquared.LinearRAM.AfterTop

@[expose] public section

/-! # Only the auxiliary histories and their byte bounds remain after marked replay -/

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


open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

def envelopeAt (x : Wire.Job) (aux : AuxWire (VectorEntry.extra x.F depth)) : Encoding x :=
  ⟨MarkedChart.wire x.F depth x.hd,aux,fun _ => True,fun _ => True⟩

abbrev fixed (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
    (aux : AuxWire (VectorEntry.extra x.F depth)) :=
  tagged main cov pol B r A D a b x h (MarkedChart.wire x.F depth x.hd) aux

abbrev allJobs (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D)) :=
  retain main cov pol B r A D a b x h (fun _ => True) (fun _ => True)

def Auxiliary : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (y : β → Wire.Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd (Top.policy A D),
    let N := fun t => netAt net (y t) (h t)
    ∃ (T : ∀ t, AuxWire (VectorEntry.extra (y t).F depth)) (K : β → ℕ) (U : β → Stack.Rule),
      let E := fun t => fixed main cov pol B r A D a b (y t) (h t) (T t)
      Num Δ K ∧ Stack.Uniform Δ U ∧
      (∀ t, Job.AlongExtra (N t) (h t) P f e
        (allJobs main cov pol B r A D a b (y t) (h t))) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))

set_option maxHeartbeats 850000 in
theorem marked (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (render : RecoveryPlay.Renders)
    (run : Auxiliary main cov pol B r A D a b P f e) :
    AfterTop main cov pol B r A D a b P f e := by
  intro β Δ y read h
  obtain ⟨T,K,U,hk,hu,along,aux⟩ := run y read h
  let E := fun t => fixed main cov pol B r A D a b (y t) (h t) (T t)
  let port := fun t => root main cov pol B r A D a b (y t) (h t) (E t) P f e
  refine ⟨fun t => envelopeAt _ (T t),K,U,fun t => preliminary main (port t),
    hk,hu,?_,along,?_,aux⟩
  · exact seeds (y := y) main cov pol B r A D a b h E P f e hf render (fun _ => rfl)
  intro t z _ _
  exact filled main cov pol B r A D a b (y t) (h t) z (E t) P f e
    (allJobs main cov pol B r A D a b (y t) (h t)) hf
    ⟨fun _ => rfl,fun _ _ => rfl⟩ (fun _ => True.intro)

end GI.LogSquared.Wide.Wire.LinearPlay
end
