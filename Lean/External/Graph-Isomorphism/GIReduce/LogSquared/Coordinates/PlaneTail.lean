module

public import GIReduce.LogSquared.Coordinates.PlaneScan

@[expose] public section

/-! # Filter the orthogonal complement in its inherited order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Orthogonal GI.Height.OuterBudget.Quad
open GI.LogSquared.Classical.Polar GI.LogSquared.Models
open QuadraticMap Module

namespace PlaneScan
variable {F W : Type} [Field F] [DecidableEq F] [Finite F] [AddCommGroup W] [Module F W]
    [Finite W] (Q : QuadraticForm F W) (s : List W)


variable {Q} (P : Plane Q)

def restrict (z : W) : Option P.rest :=
  if h : polar Q P.u z = 0 ∧ polar Q P.v z = 0 then some ⟨z,(P.mem_rest z).mpr h⟩ else none

def tail := s.filterMap (restrict P)

omit [Finite W] [Finite F] in
theorem full (hs : ∀ x, x ∈ s) (z : P.rest) : z ∈ tail s P := by
  refine List.mem_filterMap.mpr ⟨z.val,hs z.val,?_⟩
  rw [restrict,dite_eq_left ((P.mem_rest z.val).mp z.property)]

omit [Finite W] [Finite F] in
theorem shorter : (tail s P).length ≤ s.length := List.length_filterMap_le _ _

end PlaneScan

end GI.LogSquared.Coordinates.Native
end
