module

public import Isomorphism.LogSquared.FrameRAM.DescentPoints

@[expose] public section

/-! # Inherit the exposed inputs once the child matrices are read -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
open GI.LogSquared.Positions GI.Service
namespace Sheet
variable {b : Sheet} {x : b.Mark}

namespace Descent
variable (c : Descent x) {p : b.node.Model}

variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {x : ∀ i, (b i).Mark}
    {p : ∀ i, (b i).node.Model} (c : ∀ i, Descent (x i))
    {R : ∀ i, Model.Room (p i)} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {t : ∀ i, (b i).group} {ys : ∀ i, List (b i).node.Y}

variable (board : Board Γ b l ys)
    (view : Projected Γ D w x t (fun i => numbering (p i) (x i)))
include board view

theorem entry (d : Data Γ (fun i => (c i).child (p i))) :
    Entry Γ (fun i => (c i).child (p i)) (fun i => positions (b := b i) (l i)) := by
  have s := Survive.listed (B := fun i => (b i).B) board.entry.toWeights board.mask
  exact ⟨d,⟨sites c board view,fun i => Survive.distinct _ _ (board.entry.distinct i),
    Survive.weight s board.entry.toWeights⟩,
    board.entry.cutoff,board.entry.cap⟩

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
