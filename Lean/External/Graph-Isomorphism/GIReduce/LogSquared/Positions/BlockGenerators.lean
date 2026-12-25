module

public import GIReduce.LogSquared.Positions.BlockLayerPlan

@[expose] public section

/-!
# Transport the two cyclic generators through quotient and inverse-tail operations
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

variable {k G : Type} [Field k] [Group G] [Module k Z]

namespace Cover
variable (U : Cover A k G Z)

theorem move_span (x : Z) (g : G) :
    U.move (Submodule.span A {x}) g = Submodule.span A {U.act g x} := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨_,(U.compatible g a x).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = _)
    exact ⟨_,Submodule.mem_span_singleton_self x,rfl⟩

theorem shadow_span (x : Z) (j : ℕ) :
    shadow (Submodule.span A {x}) j = Submodule.span A {(stage A Z j).mkQ x} := by
  rw [shadow,Submodule.map_span,Set.image_singleton]

theorem cyclic_move {x : Z} (he : X = Submodule.span A {x}) (g : G) :
    U.move X g = Submodule.span A {U.act g x} := he ▸ U.move_span x g

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

