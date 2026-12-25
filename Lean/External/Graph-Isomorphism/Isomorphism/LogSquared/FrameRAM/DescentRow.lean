module

public import Isomorphism.LogSquared.FrameRAM.DescentFrame

@[expose] public section

/-! # Preserving both halves of a frame when lifting an element -/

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

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
variable (p : b.node.Model)

variable {l : List b.node.v.P.I} (D : b.node.Book l) (w : b.Hit)

theorem row_iff (y : (c.child p).axes.Frame) (g : c.q.H) :
    (c.raise D w p g).val.val ∈ b.node.axes.row (c.larger p y) ↔
    g ∈ (c.child p).axes.row y := by
  erw [Named.row_eq,Named.row_eq,Subgroup.mem_inf,Subgroup.mem_inf,
    Tests.mem,Tests.mem,Tests.mem,Tests.mem]
  simp only [List.forall_mem_map]
  apply and_congr
  · exact forall_congr' fun v => forall_congr' fun _ =>
      c.at_vector p _ g (c.projected D w p g) v
  exact forall_congr' fun v => forall_congr' fun _ =>
    c.at_form p _ g (c.projected D w p g) v

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
