module

public import GIReduce.LogSquared.Positions.ChartOrder
public import GIReduce.LogSquared.Positions.MixedCount

@[expose] public section

/-!
# The full faithful domain and the anchors for the light coordinates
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

variable [Fintype ι]

abbrev pointType : Fintype D.lifted.Point :=
  let _ := D.finite
  let _ : ∀ x : X, Fintype (D.lifted.locals (D.lifted.color x)) :=
    fun x => Fintype.ofEquiv _ (D.encode (A.color x)).toEquiv
  inferInstance

variable (hi : Function.Injective η)

def domain : GI.Service.Domain S D.lifted.Point where
  ρ := D.lifted.mixedAction.comap η
  faithful := by
    intro a b he
    apply hi
    apply D.lifted.mixed_faithful
    ext x : 1
    simpa only [RightAction.toPerm_apply,RightAction.comap_act,map_inv] using DFunLike.congr_fun he x
  points := orderedPoints D
  covers := ordered_full D
  nodup := ordered_distinct D

def anchor (x : Light A w u) := D.lifted.identityPoint x.val

omit [Fintype ι] in
theorem anchor_eq (x : Light A w u) :
    (slots (light D η)).idle x = (domain D η hi).ρ.stabilizer (anchor D x) := by
  ext g
  change g ∈ idle _ _ ↔ η g ∈ D.lifted.mixedAction.stabilizer (D.lifted.identityPoint x.val)
  rw [← D.lifted.mixed_idle]
  change g ∈ idle _ _ ↔ η g ∈ idle D.lifted.action x.val
  rw [idle_iff,idle_iff]
  exact and_congr (Subtype.ext_iff) Iff.rfl

omit [Fintype ι] in
theorem width {r : ℕ} (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)
    (h : LinearLayout A w u r p) (x : Heavy A w u) :
    (heavy D η fixedNames).width x ≤ r := (heavy_width D η fixedNames x).le.trans (h.bounded _)

end Chart

end Mixed
end GI.LogSquared.Positions
end

