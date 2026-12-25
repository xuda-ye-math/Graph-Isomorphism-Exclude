module

public import Isomorphism.LogSquared.LinearRAM.Others

@[expose] public section

/-! # Two residual branches suffice at the root network -/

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

def Residual : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (y : β → Wire.Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd (Top.policy A D),
    let N := fun t => netAt net (y t) (h t)
    let d := fun t => (y t).d
    ∃ (E : ∀ t, AuxWire (N t).X) (K : β → ℕ) (U : β → Stack.Rule)
      (C : β → Contracts) (I : ∀ t, (N t).X.Job → Prop),
      let installed := fun t => withLinear (C t)
        (root main cov pol B r A D a b (y t) (h t) (E t) P f e)
      Num Δ K ∧ Stack.Uniform Δ U ∧
      High d installed (saved y) ∧ Seeds d installed (saved y) ∧
      (∀ t, Matches (N t) (E t) Stages.linear) ∧
      (∀ t (v : GI.LogSquared.Wide.Principal.Packet (y t).F depth (y t).hd),
        I t (Stages.linear.place v)) ∧
      (∀ t, Job.AlongExtra (N t) (h t) P f e (I t)) ∧
      (∀ t (z : (y t).OrdinaryAt depth), Job.Used (N t) (h t) P f e (.inl z) →
        FrameTable.Pointwise z.frame →
        Others main cov pol B r A D a b (y t) (h t) z (E t) P f e (I t) (C t)) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))

theorem services (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (run : Residual main cov pol B r A D a b P f e) :
    LivePlay.Services main cov pol B r A D a b P f e := by
  intro β Δ y read h
  obtain ⟨E,K,U,C,I,hk,hu,up,perf,yes,valid,along,others,aux⟩ := run y read h
  let R := fun t => withLinear (C t) (root main cov pol B r A D a b (y t) (h t) (E t) P f e)
  refine ⟨E,K,U,saved y,R,I,hk,hu,read.savedWord,up,?_,perf,along,?_,aux⟩
  · exact vectors (y := y) main cov pol B r A D a b h E P f e hf (fun _ => rfl)
  · intro t z live good
    exact frames main cov pol B r A D a b (y t) (h t) z (E t) P f e (I t) (C t)
      hf (yes t) (valid t) (others t z live good)

end GI.LogSquared.Wide.Wire.LinearPlay
end
