module

public import GIReduce.LogSquared.Positions.BlockMotionParameters

@[expose] public section

/-!
# An equivariant separating family on all submodules contained in the cut band
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

open Sections
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    [Algebra (ZMod p) A] (M : Layer A (ZMod p) G)
    (P : Presentation p M.action.twist N)
local notation "R" => bandChart M P

theorem slice_le (X : Submodule A M.W) : slice M.band X ≤ band M :=
  Submodule.map_mono inf_le_right

theorem within {X : Submodule A (M.W ⧸ Sections.cut M.band)} (hx : X ≤ band M)
    (g : G) : (lower M).move X g ≤ band M := by
  rintro _ ⟨x,hx',rfl⟩
  exact (stable M g).le ⟨_,hx hx',rfl⟩

theorem inside_read {X : Submodule A (M.W ⧸ Sections.cut M.band)} (hx : X ≤ band M)
    (g : G) : ((lower M).move X g).submoduleOf (band M) =
      (bandAction M).move (X.submoduleOf (band M)) g := by
  apply Submodule.map_injective_of_injective (band M).subtype_injective
  rw [ambient (within M hx g),bandAction,Sections.Cover.inside_move,ambient hx]

def encoding :
    Encoding P.D (QuotientGroup.mk' N) (bandAction M).spaces
      ((R).parts (piece M M.left)) ((R).parts (piece M M.right))
      M.slices (slice M.band M.left) (slice M.band M.right) where
  read X := (R).parts (X.submoduleOf (band M))
  left := rfl
  right := rfl
  equivariant i g := by
    change (R).part _ (((lower M).move _ g).submoduleOf (band M)) =
      (bandAction M).move ((R).part i _) g
    rw [inside_read M (slice_le M M.left) g]
    exact (R).part_move rfl _
  carrier := {X | X ≤ band M}
  source := slice_le M _
  target := slice_le M _
  stable := fun _ hx => within M hx
  separates := by
    intro X hx Y hy he
    have hm := (R).separates (X.submoduleOf (band M)) (Y := Y.submoduleOf (band M))
      (fun l => congrFun he l)
    exact (ambient hx).symm.trans ((congrArg (Submodule.map (band M).subtype) hm).trans
      (ambient hy))

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

