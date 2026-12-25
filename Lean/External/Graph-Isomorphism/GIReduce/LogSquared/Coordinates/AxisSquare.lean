module

public import GIReduce.LogSquared.Coordinates.AxisUnit
public import GIReduce.LogSquared.Coordinates.TensorIndex

@[expose] public section

/-! # Split each matrix unit into the two row-major factors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open scoped TensorProduct
namespace TensorIndex
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] {n : ℕ}
    (b : Basis (Fin n) E V)

theorem axis_square (i j : Fin (n*n)) :
    axisUnit (square b) i j =
      TensorProduct.map
        (axisUnit b (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1)
        (axisUnit b (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨w,x⟩,rfl⟩ := finProdFinEquiv.surjective j
  apply (square b).ext
  intro k
  obtain ⟨⟨r,s⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [axisUnit_apply]
  simp only [axisUnit_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq,
    pair,TensorProduct.map_tmul]
  by_cases a : r = w <;> by_cases d : s = x <;> simp [a,d]

end TensorIndex

end GI.LogSquared.Coordinates.Native
end
