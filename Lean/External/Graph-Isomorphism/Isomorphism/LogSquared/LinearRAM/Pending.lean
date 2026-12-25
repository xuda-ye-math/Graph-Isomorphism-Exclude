module

public import Isomorphism.LogSquared.LinearRAM.Tagged

@[expose] public section

/-! # Discharging the linear encoding and preservation conditions -/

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

structure Encoding (x : Wire.Job) where
  mark : AuxWire (Active.packets x.F depth x.hd)
  aux : AuxWire (VectorEntry.extra x.F depth)
  left : (Active.packets x.F depth x.hd).Job → Prop
  right : (VectorEntry.extra x.F depth).Job → Prop

variable (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (B : Cyclic.Block)
    (r : GI.Tables.Rates) (A D : Monomial) (a b : ℕ)

variable (P : Projections (Top.policy A D) CompactPlay.width) (f : Responses) (e : ℕ)
local notation "net" => networks main cov pol B r A D a b

def Pending : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (y : β → Wire.Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd (Top.policy A D),
    let N := fun t => netAt net (y t) (h t)
    let d := fun t => (y t).d
    ∃ (T : ∀ t, Encoding (y t)) (K : β → ℕ) (U : β → Stack.Rule) (C : β → Contracts),
      let E := fun t => tagged main cov pol B r A D a b (y t) (h t) (T t).mark (T t).aux
      let I := fun t => retain main cov pol B r A D a b (y t) (h t) (T t).left (T t).right
      let installed := fun t => withLinear (C t)
        (root main cov pol B r A D a b (y t) (h t) (E t) P f e)
      Num Δ K ∧ Stack.Uniform Δ U ∧
      High d installed (saved y) ∧ Seeds d installed (saved y) ∧
      (∀ t, Job.AlongExtra (N t) (h t) P f e (I t)) ∧
      (∀ t (z : (y t).OrdinaryAt depth), Job.Used (N t) (h t) P f e (.inl z) →
        FrameTable.Pointwise z.frame →
        Others main cov pol B r A D a b (y t) (h t) z (E t) P f e (I t) (C t)) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))

theorem connect (run : Pending main cov pol B r A D a b P f e) :
    Residual main cov pol B r A D a b P f e := by
  intro β Δ y read h
  obtain ⟨T,K,U,C,hk,hu,up,perf,along,others,aux⟩ := run y read h
  exact ⟨fun t => tagged main cov pol B r A D a b (y t) (h t) (T t).mark (T t).aux,
    K,U,C,fun t => retain main cov pol B r A D a b (y t) (h t) (T t).left (T t).right,
    hk,hu,up,perf,fun t => matches_tagged main cov pol B r A D a b (y t) (h t)
      (T t).mark (T t).aux,
    fun t => retain_linear main cov pol B r A D a b (y t) (h t) (T t).left (T t).right,
    along,others,aux⟩

end GI.LogSquared.Wide.Wire.LinearPlay
end
