module

public import Isomorphism.LogSquared.FrameRAM.DescentReady
public import Isomorphism.LogSquared.FrameRAM.StackInjective
public import Isomorphism.LogSquared.FrameRAM.ShelfPrepare

@[expose] public section

/-! # A band embedded in the image of an actual ordered mark -/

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

structure Anchor {b : Sheet} (x : b.Mark) (p : b.node.Model) where
  A : Type
  G : Type
  [ring : Ring A]
  [group : Group G]
  [algebra : Algebra (ZMod b.node.p) A]
  [finiteA : Finite A]
  [finiteG : Finite G]
  layer : Layer A (ZMod b.node.p) G
  N : Subgroup G
  [normal : N.Normal]
  bound : ℕ
  z : Bands.Record layer N bound
  embed : G →* image x
  injective : Function.Injective embed

namespace Anchor
attribute [instance] ring group algebra finiteA finiteG normal
variable {p : b.node.Model} (r : Anchor x p)

def host : Stacks.Host r.G where
  Y := b.node.Y
  z := b.node.z
  panel := b.node.v.P.without b.B
  incl := (image x).subtype.comp r.embed
  injective := (image x).subtype_injective.comp r.injective
  degree := b.node.degree
  act := (numbering p x).act.comp r.embed
  faithful := (numbering p x).faithful.comp r.injective

abbrev stack (j : r.z.Key) := r.z.child j r.host

def descent (j : r.z.Key) : Descent x where
  d := (r.stack j).input.d
  Output := (r.stack j).input.Output
  q := (r.stack j).input.q
  through g := (r.embed g.val).property
  bases := (r.stack j).node.B

theorem child (j : r.z.Key) : (r.descent j).child p = (r.stack j).node := rfl

end Anchor

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
