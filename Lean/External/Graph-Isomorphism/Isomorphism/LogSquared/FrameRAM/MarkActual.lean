module

public import Isomorphism.LogSquared.FrameRAM.MarkService

@[expose] public section

/-! # Close the branch intersection service by restriction to the source group -/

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
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : α → Sheet}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}

variable {w : ∀ i, (b i).Hit} {M : ∀ i, Matrix (D i) (w i)}

variable {f : ∀ i, (b i).node.Meets}

def Matrix.result {s : Sheet} {u : List s.node.v.P.I} {d : s.node.Book u}
    {z : s.Hit} (m : Matrix d z) (meet : s.node.Meets) (n : ℕ) (hn : s.K.index ≤ n) :=
  m.finish (meet s.group.subtype s.group.subtype_injective) n hn

theorem Display.result (h : Display Γ (b := b) D) (r : Saved Γ M)
    (meet : Intersections Γ (a := fun i => (b i).node) f)
    (n : α → ℕ) (hn : Num Γ n) (hi : ∀ i, (b i).K.index ≤ n i) :
    Word Γ (fun i => (b i).code ((M i).result (f i) (n i) (hi i)).answer) :=
  h.finish r (meet (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩
    (fun i => (b i).group.subtype) (fun i => (b i).group.subtype_injective)) n hn hi

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
