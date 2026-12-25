module

public import Isomorphism.LogSquared.FrameRAM.AnchorAffine

@[expose] public section

/-! # Inherit the board, restrictions, book and coefficient table for the affine child -/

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

open Blocks Blocks.Sections
open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue

namespace Anchor
variable {p : b.node.Model} (r : Anchor x p)

variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {x : ∀ i, (b i).Mark}
    {p : ∀ i, (b i).node.Model} {r : ∀ i, Anchor (x i) (p i)}
    {R : ∀ i, Model.Room (p i)} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {t : ∀ i, (b i).group} {ys : ∀ i, List (b i).node.Y}

variable {c : ∀ i, GeneratorCoset (r i).G}
    (hc : ∀ i, Bands.Data.matched (r i).layer (c i))

theorem difference (h : ContextReady Γ x p)
    (v : Homogeneous.Call.View Γ (fun i => (r i).affine (c i) (hc i))) :
    Equipped Γ (fun i => ((r i).affine (c i) (hc i)).node) := by
  obtain ⟨l,ys,R,D,w,t,b,s,k,z,d⟩ := h
  have a := v.data
  exact Descent.equipped (fun i => (r i).linearDescent (c i) (hc i)) b s k z d a
    (a.algebra (fun i => ((r i).affine (c i) (hc i)).faithful))

end Anchor

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
