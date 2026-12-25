module

public import GIReduce.LogSquared.Positions.BlockJoinedPrice

@[expose] public section

/-!
# Retyping a pair and the radical layer inside their common sum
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

theorem ambient (hx : X ≤ C) :
    (X.submoduleOf C).map C.subtype = X :=
  (Submodule.map_comap_subtype C X).trans (inf_eq_right.mpr hx)

theorem full_sum (hx : X ⊔ B = C) :
    X.submoduleOf C ⊔ B.submoduleOf C = ⊤ := by
  subst C
  apply Submodule.map_injective_of_injective (X ⊔ B).subtype_injective
  rw [Submodule.map_sup, ambient le_sup_left, ambient le_sup_right, Submodule.map_subtype_top]

theorem inner_killed (hb : B ≤ C) (hk : Ring.jacobson A • B = ⊥) :
    Ring.jacobson A • B.submoduleOf C = ⊥ := by
  apply Submodule.map_injective_of_injective C.subtype_injective
  rw [Submodule.map_smul'', ambient hb, hk, Submodule.map_bot]

def innerGen (hx : X ≤ C) {x : Z} (he : X = Submodule.span A {x}) : C :=
  ⟨x,hx (he ▸ Submodule.mem_span_singleton_self _)⟩

theorem inner_cyclic (hx : X ≤ C) {x : Z} (he : X = Submodule.span A {x}) :
    X.submoduleOf C = Submodule.span A {innerGen hx he} := by
  apply Submodule.map_injective_of_injective C.subtype_injective
  rw [ambient hx, Submodule.map_span, Set.image_singleton]
  exact he

theorem inner_dim (k : Type) [Field k] [Module k Z] [Algebra k A] [IsScalarTower k A Z]
    (hb : B ≤ C) : finrank k (B.submoduleOf C) = finrank k B :=
  ((Submodule.submoduleOfEquivOfLe hb).restrictScalars k).finrank_eq

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

