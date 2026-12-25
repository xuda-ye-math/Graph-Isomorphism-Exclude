module

public import Isomorphism.LogSquared.CarrierRAM.Storage
public import Isomorphism.LogSquared.CarrierRAM.Body

@[expose] public section

/-! # Reduction to three executable payload handlers -/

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
local notation "T" => networkTree N h
local notation "E" => carrier main cov pol B r A D a b x h
local notation "supply" => x.supply (u := Early.sources depth CompactPlay.width) P f e

def Paid (C : Code) : Prop :=
  ∀ z : (N).X.Job, Used N h P f e (.inr z) → allowed main cov pol B r A D a b x h z →
    Report (encoding N h E).wire (T).program supply C z ((N).extra z ((T).program.recall (.inr z)))

theorem extra_scripts (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    {K : ℕ} (hk : space (Cost.extent x.j depth) ≤ K) (C : Code)
    (ok : Paid main cov pol B r A D a b P f e x h C) :
    ExtraScripts N h E P f e C.total K := by
  intro z hz
  obtain ⟨hi,ho⟩ := storage main cov pol B r A D a b P f e x h hk hf z hz
  have valid := actual_extra main cov pol B r A D a b P f e x h
    (VectorEntry.Carrier.wire x.F depth) hf z hz
  refine ⟨hi,ho,?_⟩
  exact VectorEntry.Carrier.emit (encoding N h E).wire (T).program supply C z _ rfl rfl rfl (ok z hz valid)

def Payloads : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (y : β → Wire.Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd (Top.policy A D),
    ∃ C : β → Code, Code.Uniform Δ C ∧
      ∀ t, Paid main cov pol B r A D a b P f e (y t) (h t) (C t)

theorem auxiliary (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (ok : Payloads main cov pol B r A D a b P f e) :
    Auxiliary main cov pol B r A D a b P f e := by
  intro β Δ y read hard
  obtain ⟨K,hk,bound⟩ := capacity read
  obtain ⟨C,uniform,run⟩ := ok y read hard
  refine ⟨fun t => VectorEntry.Carrier.wire (y t).F depth,K,fun t => (C t).total,hk,
    Code.uniform_total uniform,?_,?_⟩
  · exact fun t => all_extra main cov pol B r A D a b P f e (y t) (hard t)
      (VectorEntry.Carrier.wire (y t).F depth) hf
  exact fun t => extra_scripts main cov pol B r A D a b P f e (y t) (hard t)
    hf (bound t) (C t) (run t)

end GI.LogSquared.Wide.Wire.LinearPlay
end
