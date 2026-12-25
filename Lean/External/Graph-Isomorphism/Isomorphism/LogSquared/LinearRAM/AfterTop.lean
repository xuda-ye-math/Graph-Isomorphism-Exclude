module

public import Isomorphism.LogSquared.LinearRAM.Cells

@[expose] public section

/-! # Reducing the two projected branches to coordinate rendering and the marked orbit case -/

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

def AfterTop : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (y : β → Wire.Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd (Top.policy A D),
    let N := fun t => netAt net (y t) (h t)
    let d := fun t => (y t).d
    ∃ (T : ∀ t, Encoding (y t)) (K : β → ℕ) (U : β → Stack.Rule) (C : β → Contracts),
      let E := fun t => tagged main cov pol B r A D a b (y t) (h t) (T t).mark (T t).aux
      let I := fun t => retain main cov pol B r A D a b (y t) (h t) (T t).left (T t).right
      let port := fun t => root main cov pol B r A D a b (y t) (h t) (E t) P f e
      let installed := fun t => withLinear (withTop main (C t) (port t)) (port t)
      Num Δ K ∧ Stack.Uniform Δ U ∧
      Seeds d installed (saved y) ∧
      (∀ t, Job.AlongExtra (N t) (h t) P f e (I t)) ∧
      (∀ t (z : (y t).OrdinaryAt depth), Job.Used (N t) (h t) P f e (.inl z) →
        FrameTable.Pointwise z.frame →
        Cells main cov pol B r A D a b (y t) (h t) z (E t) P f e (I t) (C t)) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))

theorem pending (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (render : RecoveryPlay.Renders)
    (run : AfterTop main cov pol B r A D a b P f e) :
    Pending main cov pol B r A D a b P f e := by
  intro β Δ y read h
  obtain ⟨T,K,U,C,hk,hu,perf,along,cells,aux⟩ := run y read h
  let E := fun t => tagged main cov pol B r A D a b (y t) (h t) (T t).mark (T t).aux
  let port := fun t => root main cov pol B r A D a b (y t) (h t) (E t) P f e
  refine ⟨T,K,U,fun t => withTop main (C t) (port t),hk,hu,?_,perf,along,?_,aux⟩
  · exact high (y := y) main cov pol B r A D a b h E P f e hf render (fun _ => rfl)
  intro t z used point
  exact others main cov pol B r A D a b (y t) (h t) z (E t) P f e _ (C t)
    (cells t z used point)

end GI.LogSquared.Wide.Wire.LinearPlay
end
