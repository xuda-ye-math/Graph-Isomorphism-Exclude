module

public import GIReduce.LogSquared.Positions.TreeDualBills

@[expose] public section

/-!
# The two representations retained at a selected occurrence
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

open GI.LogSquared.Models

structure Piece (T : Type) [Group T] (p r : ℕ) where
  F : Type
  [field : Field F]
  [finite : Finite F]
  [characteristic : CharP F p]
  V : Type
  [add : AddCommGroup V]
  [modF : Module F V]
  [space : Finite V]
  n : ℕ
  tag : Tagged T F V p n r

attribute [instance] Piece.field Piece.finite Piece.characteristic Piece.add Piece.modF Piece.space

namespace Piece
variable {T : Type} [Group T] {p r : ℕ} (a : Piece T p r)

def width := inheritedWidth a.F a.V
def weight := a.tag.pair.model.dimension * a.n

theorem matrix : a.weight ≤ 128 * Nat.clog 2 (Nat.card T) := a.tag.cost.matrix
theorem width_le : a.width ≤ r := a.tag.cost.fits
theorem natural : a.n ≤ 32*a.width := a.tag.cost.natural

end Piece

def changeRate := 2 * (2 + outerRate outerExponent)

structure Account {G L I : Type} [Group G] [Group L] [Fintype I]
    {T : I → Type} [∀ i, Group (T i)] (p r w : ℕ) (s : Site G L T (sectionBits r)) where
  perfect : Group.IsPerfect s.E
  fixedWidth : ℕ
  piece : ∀ i, Piece (T i) p r
  total : fixedWidth + (∑ i, (piece i).width) ≤ w
  passiveCost : Nat.clog 2 (Nat.card L) ≤ smallRate * (eighth r)^7 * fixedWidth
  localCost : r.sqrt * Nat.clog 2 (s.K.index * Nat.card (center s.E)) ≤ changeRate * w

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

