module

public import GIReduce.LogSquared.Positions.BlockIntersection
public import GIReduce.LogSquared.Positions.BlockSectionBudget

@[expose] public section

/-!
# Transport in the quotient by the common cut is exact for the two intersections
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

def quotient (hc : U.Stable C) : Cover A k G (Z ⧸ C) where
  act := U.down hc
  twist := U.twist
  compatible := U.down_smul hc
  unit g t := by
    obtain ⟨a,ha⟩ := U.unit g t
    exact ⟨a,U.down_unit hc g t ha⟩

theorem quotient_move (hc : U.Stable C) (X : Submodule A Z) (g : G) :
    (U.quotient hc).move (X.map C.mkQ) g = (U.move X g).map C.mkQ := by
  apply SetLike.coe_injective
  change U.down hc g '' (X.map C.mkQ : Set (Z ⧸ C)) = _
  rw [Submodule.map_coe, Submodule.map_coe, Set.image_image]
  change _ = C.mkQ '' (U.act g '' (X : Set Z))
  rw [Set.image_image]
  rfl

omit [Algebra k A] [IsScalarTower k A Z] in
theorem monotone (g : G) : Monotone fun X => U.move X g :=
  fun X Y h _ he => Set.image_mono (show (X : Set Z) ⊆ Y from h) he

variable (hb : U.Stable B)

theorem slice_iff (hk : Ring.jacobson A • B = ⊥) (hx : X ⊔ B = ⊤) (hy : Y ⊔ B = ⊤) (g : G) :
    (U.quotient (C := cut B) (U.stable_cut hb)).move (slice B X) g = slice B Y ↔
      U.move (X ⊓ B) g = Y ⊓ B := by
  rw [slice,slice,U.quotient_move]
  exact recover ((U.stable_cut hb g).ge.trans (U.monotone g (cut_le hk hx))) (cut_le hk hy)

theorem slice_ambient :
    (U.quotient (C := cut B) (U.stable_cut hb)).Stable (B.map (cut B).mkQ) := by
  intro g
  rw [U.quotient_move, hb g]

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

