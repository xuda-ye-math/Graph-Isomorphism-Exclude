module

public import Isomorphism.LogSquared.FrameRAM.Descent

@[expose] public section

/-! # Masks commute with the padded embedding of a descendant -/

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

def expand (C : Finset (b.node.v.P.without b.B).I) : Finset b.node.v.P.I :=
  C.image Subtype.val

theorem mem_expand (C : Finset (b.node.v.P.without b.B).I)
    (j : (b.node.v.P.without b.B).I) : j.val ∈ expand (b := b) C ↔ j ∈ C := by
  constructor
  · intro h
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp h
    exact Subtype.ext e ▸ hk
  exact fun h => Finset.mem_image_of_mem Subtype.val h

theorem pad_clip (C : Finset (c.child p).v.P.I) (g : (c.child p).Universe) :
    b.node.pad b.B (Model.clip (v := c.child p) C g) =
      Model.clip (v := b.node) (expand (b := b) C) (b.node.pad b.B g) := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases h : j ∈ b.B
  · simp [pad,Model.clip,h]
  · have he := mem_expand (b := b) C ⟨j,h⟩
    change j ∈ _ ↔ _ at he
    simp [pad,Model.clip,h]
    let w : (b.node.v.P.without b.B).I := ⟨j,h⟩
    change (if w ∈ (show Finset (b.node.v.P.without b.B).I from C) then
      (1 : b.node.v.P.T j) else (g.1 w : b.node.v.P.T j)) =
      if j ∈ expand (b := b) C then (1 : b.node.v.P.T j) else (g.1 w : b.node.v.P.T j)
    exact if_congr he.symm rfl rfl

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
