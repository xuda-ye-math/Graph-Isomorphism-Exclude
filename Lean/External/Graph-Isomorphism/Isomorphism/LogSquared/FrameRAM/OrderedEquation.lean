module

public import Isomorphism.LogSquared.FrameRAM.OrderedImages
public import GIReduce.LogSquared.Positions.TreeOrdered

@[expose] public section

/-! # Identify the stabilizer equation with transport between the computed spans -/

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
variable {b : Sheet} {l : List b.node.v.P.I} (D : b.node.Book l)
    (w : b.Hit) (x : b.Mark) (t : b.group)


open GI.Service
variable (ys : List b.node.Y) (m : b.node.Meets)

theorem Hit.equation (g : b.stop x) (s : List b.group) (hs : listGroup s = locker x) :
    g ∈ arrows w x t ↔
      (rowSpan b.node.F (b.images s b.origin)).map (b.lifts.lift g.val).val.unop =
        rowSpan b.node.F (b.images s (w.destination t)) := by
  rw [b.images_span s _ x hs,b.images_span s _ x hs]
  change Batch.rowTest b.lifts (b.node.inside b.B) b.marks b.origin
    w.success.inside (g.val*t) x ↔ _
  rw [Batch.rowTest_pair _ _ _ _ _ _ _ _ g.property]
  have k : b.marks.act x g.val = b.marks.act (b.marks.act x t) t⁻¹ :=
    ((b.marks.mem_stabilizer _ _).mp g.property).trans (b.marks.act_inv _ _).symm
  have ht := Batch.target_generated b.lifts (b.node.inside b.B) b.marks x w.success.inside t
  constructor
  · intro h
    exact (congrArg (fun a : Batch.RowPoint b.lifts (b.node.inside b.B) b.marks =>
      a.val.2) h).trans ht
  · intro h
    exact Subtype.ext (Prod.ext k (h.trans ht.symm))

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
