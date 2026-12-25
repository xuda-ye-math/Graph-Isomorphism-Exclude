module

public import Isomorphism.LogSquared.FrameRAM.Column
public import Isomorphism.LogSquared.FrameRAM.HomogeneousStorage

@[expose] public section

/-! # For homogeneous linearization the single coefficient is the identity -/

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
variable {F A V : Type} [Field F] [Ring A] [Algebra F A] [AddCommGroup V]
    [Module F V] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V] {m : ℕ}
    (b : Basis (Fin m) F A)

theorem scalar {b : Basis (Fin 1) F A} (h : ∀ i, b i = 1)
    (V : Type) [AddCommGroup V] [Module F V] [Module.Finite F V] [Module Aᵐᵒᵖ V]
    [IsScalarTower F Aᵐᵒᵖ V] : Thin b V := by
  let _ : Module.Finite F A := Module.Finite.of_basis b
  have eq (i : Fin 1) : operator b V i = LinearMap.id := by
    rw [operator,h,MulOpposite.op_one,map_one]
    rfl
  have si (i : Fin 1) (x : V) : slice b i x = rowSpan F (cyclicRows b x) := by
    rw [slice,eq,Submodule.map_id]
  refine ⟨fun i x y e => (si i x).symm.trans (e.trans (si i y)),?_⟩
  intro i x
  have le : finrank F (slice b i x) ≤ 1 := by
    rw [si,cyclicRows,Coordinates.rowSpan_image,Coordinates.spans,Submodule.map_top]
    exact (LinearMap.finrank_range_le _).trans (by
      rw [finrank_eq_card_basis b,Fintype.card_fin])
  exact (Nat.mul_le_mul le (Submodule.finrank_le _)).trans (one_mul _).le

theorem line (a : Homogeneous.Call) : a.node.Thin := by
  exact scalar (b := a.node.B.coeff) (fun i => Homogeneous.scalar_one (p := a.p) (W := a.W) i) a.node.V
end Column

end Node

end GI.LogSquared.FrameRAM
end
