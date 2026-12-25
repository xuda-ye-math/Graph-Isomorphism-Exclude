module

public import Isomorphism.LogSquared.FrameRAM.OrderedProblem
public import Isomorphism.First.Alternative.Short.Pullback.Restored

@[expose] public section

/-! # Descend the ordered equation to precisely the image of the stabilizer -/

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

open GI.LogSquared.Positions GI.Faithful GI.RAM.ShortRead
open scoped _root_.Classical

namespace Sheet

abbrev outside (b : Sheet) := Discrepancy.outside b.node.labels b.node.passiveMap b.B

theorem outside_ker (b : Sheet) : b.outside.ker = b.node.inside b.B :=
  Passive.outside_eq _ _ _

variable {b : Sheet} (x : b.Mark)

abbrev projected := Batch.projection b.marks x b.outside
abbrev image := (projected x).range
abbrev send := (projected x).rangeRestrict

theorem onto : Function.Surjective (send x) := (projected x).rangeRestrict_surjective

abbrev transport := Batch.onImage b.lifts (b.node.inside b.B) b.marks x b.outside b.outside_ker

def Hit.required (w : b.Hit) (t : b.group) : Set (image x) :=
  {g | (transport x).act (Batch.sourcePoint b.lifts (b.node.inside b.B) b.marks x b.origin) g =
    Batch.targetPoint b.lifts (b.node.inside b.B) b.marks x w.success.inside t}

theorem Hit.preimage (w : b.Hit) (t : b.group) :
    (send x) ⁻¹' w.required x t = arrows w x t := by
  ext g
  exact (Batch.ordered_iff b.lifts (b.node.inside b.B) b.marks x b.outside b.outside_ker
    b.origin w.success.inside g t).symm

theorem atRow_inj : Function.Injective (atRow x) :=
  b.node.faithful.comp (b.group.subtype_injective.comp (b.stop x).subtype_injective)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
