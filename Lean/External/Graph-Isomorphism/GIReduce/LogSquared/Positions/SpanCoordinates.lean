module

public import GIReduce.LogSquared.Positions.SpanProduct

@[expose] public section

/-!
# Using the original characteristic-p chart groups as independent factors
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
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq

abbrev HeavyProduct := ∀ i : Heavy A w u, (D.chart (A.color i.val)).G

def coordinates : heavyCore D ≃* HeavyProduct D where
  toFun g i := (D.encode (A.color i.val)).symm (coreProduct D g i)
  invFun a := (coreProduct D).symm (fun i => D.encode (A.color i.val) (a i))
  left_inv g := by
    apply (coreProduct D).injective
    rw [MulEquiv.apply_symm_apply]
    exact funext fun i => (D.encode _).apply_symm_apply _
  right_inv a := by
    dsimp only
    funext i
    rw [MulEquiv.apply_symm_apply]
    exact (D.encode _).symm_apply_apply _
  map_mul' g k := by
    funext i
    rw [map_mul,Pi.mul_apply,map_mul]
    rfl

omit [DecidableEq X] in
theorem same_characteristic (i : Heavy A w u) : CharP (D.chart (A.color i.val)).F p :=
  D.heavy _ i.property

theorem coordinates_base (a : HeavyProduct D) (i : Heavy A w u) :
    ((coordinates D).symm a).val.val.base i.val = (D.encode (A.color i.val) (a i)).val := by
  have h := congrFun ((coordinates D).apply_symm_apply a) i
  exact congrArg Subtype.val (((D.encode (A.color i.val)).apply_symm_apply
    (tupleAt D ((coordinates D).symm a) i)).symm.trans
    (congrArg (D.encode (A.color i.val)) h))

end Chart

end Mixed
end GI.LogSquared.Positions
end

