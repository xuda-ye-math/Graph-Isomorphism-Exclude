module

public import Isomorphism.LogSquared.FrameRAM.Equipped

@[expose] public section

/-! # Transfer the full context with no solver assumption -/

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
open GI.RAM.Auxiliary.SingleExponential
attribute [local instance] coeffAlg coeffTower oppTower
variable (hc : Model.Cuts Γ p l) (hr : Model.Ready Γ R) (d : Book.Read Γ D)
include board view hc hr d

theorem equipped (hd : Data Γ (fun i => (c i).child (p i)))
    (hf : Nonunit.Visible Γ (fun i => ((c i).child (p i)).scalarBasis)) :
    Equipped Γ (fun i => (c i).child (p i)) :=
  ⟨fun i => positions (b := b i) (l i),ys,fun i => (c i).model (p i),
    fun i => (c i).room (R i),fun i => (c i).book (p i) (D i) (board.entry.distinct i),
    entry c board view hd,points c board view,cuts c board.entry board.mask hc,
    ready c hr,read c board d view,hf⟩

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
