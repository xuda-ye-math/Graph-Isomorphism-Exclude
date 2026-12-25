module

public import Isomorphism.LogSquared.FrameRAM.ImageMeet

@[expose] public section

/-! # A smaller cyclic job in the image outside the batch -/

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

structure Descent {b : Sheet} (x : b.Mark) where
  d : ℕ
  Output : Type
  q : Cyclic b.node.Z (b.node.RemainingGroup b.B) d Output
  through : ∀ g, q.incl g ∈ image x
  bases : Bases (p := b.node.p) (Y := b.node.Y) (z := b.node.z)
    ⟨b.node.v.P.without b.B,d,Output,q⟩

namespace Descent
variable (c : Descent x)

def inside : c.q.H →* image x := c.q.incl.codRestrict _ c.through

def child (p : b.node.Model) : Node where
  p := b.node.p
  Y := b.node.Y
  z := b.node.z
  v := ⟨b.node.v.P.without b.B,c.d,c.Output,c.q⟩
  B := c.bases
  degree := b.node.degree
  act := p.perm.comp ((b.node.pad b.B).comp c.q.incl)
  faithful := p.faithful.comp ((b.node.pad_injective b.B).comp c.q.injective)

def model (p : b.node.Model) : (c.child p).Model :=
  ⟨p.perm.comp (b.node.pad b.B),p.faithful.comp (b.node.pad_injective b.B),fun _ => rfl⟩

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
