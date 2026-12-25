module

public import GIReduce.LogSquared.Positions.TreeDualPanelEntry

@[expose] public section

/-!
# Keep the inherited action when deleting a complementary batch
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
open Module GI.LogSquared.Models
variable {p r : ℕ} {z : Limits}

/-- The actual group in the panel acts on a second space.
A frame keeps this space even if the active group has become smaller. -/
structure InheritedAction (G : Type) [Group G] (p r : ℕ) where
  F : Type
  [field : Field F]
  [finite : Finite F]
  [characteristic : CharP F p]
  V : Type
  [add : AddCommGroup V]
  [space : Module F V]
  [vectors : Finite V]
  matrix : G →* (V ≃ₗ[F] V)
  central : matrix.ker ≤ center G
  width : inheritedWidth F V ≤ r
  charge : r.sqrt * Nat.clog 2 (Nat.card matrix.ker) ≤ 1024 * inheritedWidth F V

attribute [instance] InheritedAction.field InheritedAction.finite InheritedAction.characteristic
  InheritedAction.add InheritedAction.space InheritedAction.vectors

structure Atlas (P : Panel z) (p r : ℕ) where
  slots : ∀ i, InheritedAction (P.T i) p r
  weights : ∀ i, P.w i = 33 * inheritedWidth (slots i).F (slots i).V

variable {P : Panel z} (a : Atlas P p r)

def Atlas.sum := ∑ i, inheritedWidth (a.slots i).F (a.slots i).V

def Atlas.drop (B : Finset P.I) : Atlas (P.without B) p r where
  slots i := a.slots i.val
  weights i := a.weights i.val

theorem Atlas.drop_sum (B : Finset P.I) : (a.drop B).sum ≤ a.sum := by
  let w := fun i => inheritedWidth (a.slots i).F (a.slots i).V
  change (∑ i, rest B w i) ≤ ∑ i, w i
  rw [rest_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem Atlas.charge :
    r.sqrt * (∑ i, Nat.clog 2 (Nat.card (a.slots i).matrix.ker)) ≤ 1024 * a.sum := by
  rw [Atlas.sum,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (a.slots i).charge

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

