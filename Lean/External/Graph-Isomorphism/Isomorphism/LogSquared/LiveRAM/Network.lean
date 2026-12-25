module

public import Isomorphism.LogSquared.LiveRAM.Needed
public import Isomorphism.LogSquared.LiveRAM.Players

@[expose] public section

/-! # Installing the decoded players against the actual three residual programs -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track CompactPlay

variable (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (B : Cyclic.Block)
    (r : GI.Tables.Rates) (A D : Monomial) (a b : ℕ)

variable (P : Projections (Top.policy A D) CompactPlay.width) (f : Responses) (e : ℕ)
local notation "net" => networks main cov pol B r A D a b

def Services : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (y : β → Wire.Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd (Top.policy A D),
    let N := fun t => netAt net (y t) (h t)
    let d := fun t => (y t).d
    ∃ (E : ∀ t, AuxWire (N t).X) (K : β → ℕ) (U : β → Stack.Rule)
      (rest : β → Bits) (C : β → Contracts) (I : ∀ t, (N t).X.Job → Prop),
      Num Δ K ∧ Stack.Uniform Δ U ∧ Word Δ rest ∧
      High d C rest ∧ Vectors d C rest ∧ Seeds d C rest ∧
      (∀ t, Job.AlongExtra (N t) (h t) P f e (I t)) ∧
      (∀ t (z : (y t).OrdinaryAt depth), Job.Used (N t) (h t) P f e (.inl z) →
        FrameTable.Pointwise z.frame →
        Frames main cov pol B r A D a b (y t) (h t) z (E t) P f e (I t) (C t)) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))

theorem concrete (run : Services main cov pol B r A D a b P f e) :
    Concrete main cov pol B r A D a b P f e := by
  intro β Δ y read h
  obtain ⟨E,K,U,rest,C,I,hk,hu,hr,up,lin,perf,along,legs,aux⟩ := run y read h
  refine ⟨E,K,U,rest,fun t => (C t).result,I,hk,hu,hr,three up lin perf,along,?_,aux⟩
  intro t z live good
  exact needed main cov pol B r A D a b (y t) (h t) z (E t) P f e (I t) (C t)
    (legs t z live good)

end GI.LogSquared.Wide.Wire.LivePlay
end
