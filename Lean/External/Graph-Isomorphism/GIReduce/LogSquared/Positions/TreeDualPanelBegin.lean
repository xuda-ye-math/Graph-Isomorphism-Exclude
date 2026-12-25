module

public import GIReduce.LogSquared.Positions.TreeDualPanelBoundaries

@[expose] public section

/-!
# Recover the previous passive coordinates from the faithful permutation image
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.LogSquared.Models FrameTree
variable {p r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
    [∀ i, Group (T i)] [∀ i, DecidableEq (T i)] (b : ∀ i, Piece (T i) p r)
    (t : ℕ) (hc : Fintype.card I + 1 ≤ 2^(32*r))


open Function
variable {m : ℕ} [Fact p.Prime] {P Y α : Type} [Group P]
    (τ : P →* Equiv.Perm Y) (ht : Injective τ)
    (j : Cyclic (ZMod p) (nextGroup b P) m α)


variable {O Z : Type} [Fintype O] {B : O → PassiveFactor p r} (data : PassiveData P Z B)

local notation "V₀" => frameEntry b t hc τ ht j

theorem frame_range : (perm (V₀).q.incl).toPerm.range ≤ τ.range := by
  rw [perm,RightAction.toPerm_ofPerm]
  rintro y ⟨x,rfl⟩
  exact ⟨(j.incl x).1,rfl⟩

def passiveEntry : PassiveData (perm (V₀).q.incl).toPerm.range Z B :=
  let e := (MulEquiv.ofBijective τ.rangeRestrict
    ⟨fun _ _ h => ht (congrArg Subtype.val h),τ.rangeRestrict_surjective⟩).symm
  restrictPassive data (e.toMonoidHom.comp (inclusion (frame_range b t hc τ ht j)))
    (e.injective.comp (inclusion_injective _))

variable {W u : ℕ} (hw : currentWidth b B ≤ W) (hu : (childNamed b j).squareCost ≤ u)

include hw hu in
def initialData : FrameData (V₀) Z B W u where
  atlas := activeAtlas b t hc
  passive := passiveEntry b t hc τ ht j data
  sum := hw
  score := (active_score b t hc).le.trans ((child_square b j).symm.le.trans hu)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

