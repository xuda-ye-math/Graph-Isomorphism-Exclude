module

public import GIReduce.LogSquared.Positions.BlockRetype

@[expose] public section

/-!
# Restricting twisted lifts to the common invariant sum preserves the whole transporter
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
variable (U : Cover A k G Z) [Algebra k A] [IsScalarTower k A Z]

def inside (hc : U.Stable C) : Cover A k G C where
  act g := (U.act g).ofSubmodules (C.restrictScalars k) (C.restrictScalars k)
    (SetLike.coe_injective (congrArg (fun T : Submodule A Z => (T : Set Z)) (hc g)))
  twist := U.twist
  compatible g a x := Subtype.ext (U.compatible g a x)
  unit g h := by
    obtain ⟨a,ha⟩ := U.unit g h
    exact ⟨a, fun x => Subtype.ext (ha x)⟩

theorem inside_move (hc : U.Stable C) (P : Submodule A C) (g : G) :
    ((U.inside hc).move P g).map C.subtype = U.move (P.map C.subtype) g := by
  apply SetLike.coe_injective
  rw [Submodule.map_coe]
  change C.subtype '' ((U.inside hc).act g '' (P : Set C)) =
    U.act g '' ((P.map C.subtype) : Set Z)
  rw [Submodule.map_coe, Set.image_image, Set.image_image]
  rfl

theorem inside_iff (hc : U.Stable C) (hx : X ≤ C) (hy : Y ≤ C) (g : G) :
    (U.inside hc).move (X.submoduleOf C) g = Y.submoduleOf C ↔ U.move X g = Y := by
  rw [← (Submodule.map_injective_of_injective C.subtype_injective).eq_iff,
    U.inside_move, ambient hx, ambient hy]

theorem inside_stable (hc : U.Stable C) (hb : U.Stable B) (hle : B ≤ C) :
    (U.inside hc).Stable (B.submoduleOf C) := fun g =>
  (U.inside_iff hc hle hle g).mpr (hb g)

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

