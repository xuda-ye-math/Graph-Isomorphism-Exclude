module

public import Isomorphism.LogSquared.FrameRAM.AffineDelivery
public import Isomorphism.LogSquared.FrameRAM.AnchorBatch

@[expose] public section

/-! # The difference job lies in the same remaining panel as the stack jobs -/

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


variable (c : GeneratorCoset r.G) (hc : Bands.Data.matched r.layer c)

abbrev affine := r.z.d.affineJob c hc r.host

def linearDescent : Descent x where
  d := (r.affine c hc).input.d
  Output := (r.affine c hc).input.Output
  q := (r.affine c hc).input.q
  through g := (r.embed g.val).property
  bases := (r.affine c hc).node.B

theorem linear_child : (r.linearDescent c hc).child p = (r.affine c hc).node := rfl

theorem linear_size :
    (r.affine c hc).node.v.d = Sections.height b.node.Z (Bands.Data.factor r.layer) + 1 :=
  r.z.d.affine_size c hc r.host

end Anchor

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
