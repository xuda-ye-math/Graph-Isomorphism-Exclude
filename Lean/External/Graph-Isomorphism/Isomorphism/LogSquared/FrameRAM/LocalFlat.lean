module

public import Isomorphism.LogSquared.FrameRAM.LocalGenerators
public import Isomorphism.LogSquared.FrameRAM.LocalDimension
public import GIReduce.LogSquared.Positions.TreeDualFlagRows

@[expose] public section

/-! # Membership and action queries on the original vector list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
abbrev Space.Flat (a : Space) := Submodule a.F a.V
abbrev Space.Motion (a : Space) := a.G →* (a.V ≃ₗ[a.F] a.V)

open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}

theorem implies {P Q : α → Prop} (u : Num Γ (fun i => bit (P i)))
    (v : Num Γ (fun i => bit (Q i))) : Num Γ (fun i => bit (P i → Q i)) :=
  (bit_not (bit_and u (bit_not v))).congr fun _ => congrArg bit (propext (by tauto))

theorem either {P Q : α → Prop} (u : Num Γ (fun i => bit (P i)))
    (v : Num Γ (fun i => bit (Q i))) : Num Γ (fun i => bit (P i ∨ Q i)) :=
  (bit_not (bit_and (bit_not u) (bit_not v))).congr fun _ => congrArg bit (propext (by tauto))

structure Known (Γ : Formula.Context α) {a : α → Space} (U : ∀ i, (a i).Flat) : Prop where
  mem : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ i, (a (e i)).V, Column Δ x → Num Δ (fun i => bit (x i ∈ U (e i)))

structure MotionRead (Γ : Formula.Context α) {a : α → Space} (ρ : ∀ i, (a i).Motion) : Prop where
  move : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (a (e i)).G, Label Δ g →
    ∀ x : ∀ i, (a (e i)).V, Column Δ x →
    Column Δ (fun i => ρ (e i) (g i) (x i))

theorem Known.pull (u : Known Γ U) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) : Known Δ (a := a ∘ e) (fun i => U (e i)) := by
  constructor
  intro γ Ξ k w
  exact u.mem (Loaded.extend inc w)

theorem MotionRead.pull (u : MotionRead Γ ρ) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) : MotionRead Δ (a := a ∘ e) (fun i => ρ (e i)) := by
  constructor
  intro γ Ξ k w
  exact u.move (Loaded.extend inc w)
end Local

end Node

end GI.LogSquared.FrameRAM
end
