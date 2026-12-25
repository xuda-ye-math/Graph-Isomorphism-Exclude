module

public import GIReduce.LogSquared.Positions.TreeDualPanelAtlas

@[expose] public section

/-!
# Install both representations with their distinct width sums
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


def Piece.inherited {G : Type} [Group G] (x : Piece G p r) :
    InheritedAction x.tag.pair.position p r where
  F := x.F
  V := x.V
  matrix := x.tag.ψ
  central := x.tag.central
  width := x.width_le
  charge := by
    rw [x.tag.kernel]
    exact x.tag.cost.kernel

def activeAtlas : Atlas (activePanel b t hc) p r where
  slots := fun (i : I) => (b i).inherited
  weights _ := rfl

theorem active_score :
    (activePanel b t hc).score = ∑ i, (b i).weight := by
  change (∑ i : I, finrank (b i).tag.pair.model.field (b i).tag.pair.space *
    (finrank (b i).tag.pair.model.field (b i).tag.pair.space *
      Nat.clog 2 (Nat.card (b i).tag.pair.model.field))) = _
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ Nat.mul (b i).tag.pair.dim (b i).tag.pair.width

theorem active_sum :
    (activeAtlas b t hc).sum = ∑ i, (b i).width := rfl

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

