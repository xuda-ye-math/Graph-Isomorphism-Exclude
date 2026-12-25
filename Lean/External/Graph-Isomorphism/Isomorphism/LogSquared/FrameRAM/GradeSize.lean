module

public import Isomorphism.LogSquared.FrameRAM.GradeInput

@[expose] public section

/-! # Bound the prime dimension of the orbit span by the parent dimension -/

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
open GI.Service Blocks.Operators Blocks.Sections
attribute [local instance] subModule subTower residue_normal
attribute [local instance] Blocks.Operators.tower Blocks.Operators.finiteOp
  Blocks.Operators.spaceFinite

variable {b : Sheet} {l : List b.node.v.P.I} (D : b.node.Book l)
    (w : b.Hit) {x : b.Mark} (t : b.group) (u : Numbering x)

theorem primeDimension (b : Sheet) : finrank b.node.Z b.U ≤ b.node.v.d := by
  let _ := Module.Finite.of_basis b.node.B.field
  have h := b.U.finrank_le
  rw [← Module.finrank_mul_finrank b.node.Z b.node.F b.U]
  exact (Nat.mul_le_mul_left _ h).trans_eq b.node.v.q.size

theorem price_exp (b : Sheet) : b.period = 2^(∑ j ∈ b.B, 2*b.node.v.P.w j) := by
  rw [period,Passive.rowPeriod,Finset.mul_sum]

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
