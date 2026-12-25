module

public import GIReduce.LogSquared.Positions.BlockValue
public import GIReduce.Auxiliary.Common.Preimage

@[expose] public section

/-! # Test the relations on a spanning list of coefficients -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Blocks.Sections

open GI.Position GI.Position.Batches GI.FiniteAlgebra Module

namespace CyclicValues
variable {A W : Type} [Ring A] [AddCommGroup W] [Module A W]
    {k : Type} [Field k] [Algebra k A] [Module k W] [IsScalarTower k A W]
    (b : Coordinates k W) (l : List A)

def probes : List (W →ₗ[k] k) :=
  (l ×ˢ b.tests).map fun t => t.2.comp (Algebra.lsmul k k W t.1)

theorem probe_length : (probes b l).length = l.length * b.tests.length := by
  rw [probes,List.length_map,List.length_product]

theorem probe_iff (w : W) :
    (∀ f ∈ (probes b l).map DFunLike.coe, f w = 0) ↔
      ∀ a ∈ rowSpan k l, a • w = 0 := by
  constructor
  · intro h
    let a : A →ₐ[k] End k W := Algebra.lsmul k k W
    let t := (LinearMap.applyₗ (R := k) (M₂ := W) w).comp a.toLinearMap
    have hn : rowSpan k l ≤ t.ker := by
      apply Submodule.span_le.mpr
      intro x hx
      exact b.separates (x • w) fun c hc =>
        h _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨(x,c),List.mem_product.mpr ⟨hx,hc⟩,rfl⟩,rfl⟩)
    exact fun _ ha => hn ha
  intro h f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  obtain ⟨⟨x,c⟩,hx,rfl⟩ := List.mem_map.mp hg
  exact (congrArg c (h x (row_mem (List.mem_product.mp hx).1))).trans (map_zero c)

end CyclicValues

end GI.LogSquared.Positions.Mixed.Blocks.Sections
end
