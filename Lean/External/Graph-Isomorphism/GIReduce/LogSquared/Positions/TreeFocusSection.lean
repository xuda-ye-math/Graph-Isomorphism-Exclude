module

public import GIReduce.LogSquared.Positions.TreeFocusRows

@[expose] public section

/-!
# Pull back a unit section along an inclusion without changing the coefficient ring
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
namespace Focus
variable {G H R : Type} [Group G] [Group H] [Ring R] (D : UnitSection G R) (f : H →* G)

def sectionAlong : UnitSection H R where
  B := D.B
  s h := D.s (f h)
  unital := by rw [map_one,D.unital]
  normalizes h b := D.normalizes (f h) b
  defect g h := by
    rw [map_mul]
    exact D.defect _ _

theorem span_along (L : Subgroup H) :
    (sectionAlong D f).span L = D.span (L.map f) := by
  apply congrArg AddSubgroup.closure
  ext a
  constructor
  · rintro ⟨g,hg,b,rfl⟩
    exact ⟨f g,Subgroup.mem_map_of_mem f hg,b,rfl⟩
  · rintro ⟨_,⟨g,hg,rfl⟩,b,rfl⟩
    exact ⟨g,hg,b,rfl⟩

end Focus
end Batch

end Mixed
end GI.LogSquared.Positions
end

