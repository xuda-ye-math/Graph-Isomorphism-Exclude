module

public import Isomorphism.LogSquared.FrameRAM.MovesAt
public import Isomorphism.LogSquared.FrameRAM.MovesSpace

@[expose] public section

/-! # Read inclusions and quotient sections in a common ambient basis -/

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
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
open BasisRAM GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common

variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {a : ∀ i, Moves (p i)}

structure Display (Γ : Formula.Context α) {a : ∀ i, Moves (p i)} (u : ∀ i, (a i).Space) : Prop
    extends Read Γ a where
  rows : Word Γ (fun i => BasisRAM.matrix (a i).b (u i).rows)

theorem Read.zero (h : Read Γ a) : Display Γ (fun i => (a i).zero) :=
  ⟨h,Word.const _ (Codec.nat.list.list.put [])⟩
theorem Read.whole (h : Read Γ a) : Display Γ (fun i => (a i).whole) :=
  ⟨h,h.base.basis⟩

variable {u : ∀ i, (a i).Space} (h : Display Γ u)
include h

theorem Display.pull {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Display Δ (a := fun i => a (e i)) (fun i => u (e i)) :=
  ⟨h.toRead.pull inc,h.rows.weaken inc⟩

theorem Display.includeMap : BasisRAM.Map Γ (fun i => (u i).inside.b) (fun i => (a i).b)
    (fun i => (u i).U.subtype) :=
  h.base.embedded (fun i => (u i).U) _ (fun i => (u i).spans) h.rows

theorem Display.projection : BasisRAM.Map Γ (fun i => (a i).b)
    (fun i => (u i).up.b) (fun i => (u i).U.mkQ) :=
  FactorSpace.projection h.base _ (fun i => (u i).spans) h.rows

theorem Display.sectionMap : BasisRAM.Map Γ (fun i => (u i).up.b)
    (fun i => (a i).b) (fun i => (u i).rep) :=
  FactorSpace.embedding h.base _ (fun i => (u i).spans) h.rows
end Moves

end Node

end GI.LogSquared.FrameRAM
end
