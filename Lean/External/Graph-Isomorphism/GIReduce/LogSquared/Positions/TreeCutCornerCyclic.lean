module

public import GIReduce.LogSquared.Positions.TreeCutCornerRealize

@[expose] public section

/-!
# Cyclic image tickets inherit the trivial twist at every depth
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {p : ℕ} [Fact p.Prime] {G K : Type} [Group G] [Group K]
variable {C F V : Type} [Ring C] [Field F] [Algebra F C]
    [AddCommGroup V] [Module F V] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (A : Context F G V C) (x y : V)

variable [FiniteDimensional F V] [Finite F] [Finite G] [Module.Finite F C]
    [Algebra (ZMod p) F]

omit [Finite F] [Finite G] [Module.Finite F C] [Algebra (ZMod p) F] in
theorem cyclic_untwisted (t : (cyclicCover A).Ticket x y) : Untwisted t.input := by
  intro g a
  rfl

def cyclicGrades : Graded (cyclicCover A) x y p :=
  fun t => Classical.choice (untwisted_grade t.input (cyclic_untwisted A x y t))

end Cut

end Mixed
end GI.LogSquared.Positions
end

