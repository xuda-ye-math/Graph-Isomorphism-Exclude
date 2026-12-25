module

public import GIReduce.LogSquared.Positions.BlockMotionPlacement
public import GIReduce.LogSquared.Positions.BlockArrays

@[expose] public section

/-!
# A cyclic top bounds the column rank of each actual slice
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
    (P : Presentation p M.action.twist N) (i : Fin P.n)
local notation "R" => bandChart M P
local notation "T" => topChart M P

def topBlock : (R).Block i →ₗ[P.D.K i] (T).Block i where
  toFun x := (T).coord (toTop M ((R).put i x)) i
  map_add' x y := by erw [(R).put_add,map_add,map_add,Pi.add_apply]
  map_smul' b x := by
    obtain ⟨a,ha⟩ := P.coefficient_onto i (Matrix.scalar _ b)
    erw [(R).put_smul i a b ha,map_smul,(T).right,ha,ArrayChart.times_scalar]
    rfl

theorem topBlock_put (x : (R).Block i) :
    (T).put i (topBlock M P i x) = toTop M ((R).put i x) := by
  obtain ⟨a,ha⟩ := project_surjective P.chart (Pi.single i 1)
  change (T).put i ((T).coord _ i) = _
  erw [← (T).mask i a ha,← map_smul,(R).mask i a ha,(R).at_put]

theorem topBlock_inj : Function.Injective (topBlock M P i) := by
  intro x y he
  have eq := congrArg ((T).put i) he
  rw [topBlock_put,topBlock_put] at eq
  exact ((R).at_put i x).symm.trans ((congrArg (fun z => (R).coord z i)
    (toTop_inj M eq)).trans ((R).at_put i y))

theorem embeds {X : Submodule A M.W} {x : M.W} (hx : X = Submodule.span A {x}) :
    Embeds ((R).chunk i (piece M X)) := by
  refine ⟨(T).copies i,(T).coord ((radical A M.W).mkQ x) i,
    (topBlock M P i).domRestrict _,(topBlock_inj M P i).comp Subtype.val_injective,?_⟩
  intro y
  obtain ⟨a,ha⟩ := piece_cyclic M hx _ (((R).put_mem i _ y.val).mpr y.property)
  exact ⟨P.coefficient i a,((T).right a _ i).symm.trans
    (congrArg (fun z => (T).coord z i) ha)⟩

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

