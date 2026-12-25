module

public import Isomorphism.LogSquared.FrameRAM.ColumnTransport

@[expose] public section

/-! # A nonzero frame has an explicit first coefficient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
namespace Column
variable (v : Node) (i : Fin v.B.m)

theorem positive (h : 0 < v.v.d) : 0 < v.B.m := by
  have hn : 0 < v.B.n := Nat.pos_of_mul_pos_left (v.dimension.symm ▸ h : 0 < v.B.e*v.B.n)
  let _ : Nontrivial v.V := ⟨_,_,(v.B.space.ne_zero ⟨0,hn⟩)⟩
  have : Nontrivial v.Cᵐᵒᵖ := Module.nontrivial v.Cᵐᵒᵖ v.V
  have : Nontrivial v.C := MulOpposite.unop_injective.nontrivial
  rw [← Fintype.card_fin v.B.m,← finrank_eq_card_basis v.B.coeff]
  exact Module.finrank_pos
end Column

end Node

end GI.LogSquared.FrameRAM
end
