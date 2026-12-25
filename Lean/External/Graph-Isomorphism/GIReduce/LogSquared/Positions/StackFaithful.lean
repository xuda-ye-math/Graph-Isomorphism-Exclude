module

public import GIReduce.LogSquared.Positions.StackLabels

@[expose] public section

/-!
# The named product has faithful joint coordinates and fits the original width bound
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

theorem product_idle (g : HeavyProduct D) (i : Heavy A w u) :
    (∀ v, ((productNamed D).action i).act g v = v) ↔ g i = 1 := by
  rw [productNamed,heavy_idle]
  change ((coordinates D).symm g).val.val.base i.val = 1 ↔ _
  rw [coordinates_base]
  constructor
  · intro he
    exact (D.encode _).injective (Subtype.ext (he.trans (congrArg Subtype.val
      (map_one (D.encode (A.color i.val)))).symm))
  · intro he
    rw [he,map_one]
    rfl

theorem product_faithful : (productNamed D).Faithful := by
  intro g hg
  exact funext (fun i => (product_idle D g i).mp (hg i))

theorem product_char (i : Heavy A w u) : CharP ((productNamed D).E i) p :=
  same_characteristic D i

include h in
theorem product_limits :
    3 ≤ r ∧ Nat.clog 2 (Fintype.card (Heavy A w u)+2) ≤ r ∧
      ∀ i, (productNamed D).width i ≤ r := by
  refine ⟨h.width,(Nat.clog_mono_right 2 (Nat.add_le_add_right
    ((Fintype.card_subtype_le _).trans h.slots) 2)).trans h.cutoff,fun i => ?_⟩
  rw [product_width]
  exact h.bounded _

end Chart

end Mixed
end GI.LogSquared.Positions
end

