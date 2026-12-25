module

public import GIReduce.LogSquared.Positions.TreeDualImageVector

@[expose] public section

/-!
# Reduce a simple principal equation through its endomorphism line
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
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.Vector.Affine
open Cut GI.LogSquared.Classical.Natural
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (x : Job N)
    (hi : InnerIrreducible (Cut.projective (Cut.genuine N.action)) (MonoidHom.id N.G))
    {K L B : Type} [Group K] [Group L] [Group B]
    [Finite K] [DecidableEq K] (f : K →* L) (δ : K →* B) {M : ℕ}
    (lay : ImageLayer f δ p M) (D : Domain K P) (j : N.G →* K) (hj : Function.Injective j)
    {Q : Type} {R : Q → Type} {fee : Q → ℕ} (send : Packets p f R fee)

include hi lay hj in
def principalImage {v : N.V} (h : x.origin = some v) :
    Cut.Plan R fee x.solutions (finrank (ZMod p) N.V) := by
  letI := N.coords.decEq
  by_cases hv : v = 0
  · refine fast x (x.constant ?_)
    intro g
    rw [← x.origin_some h,hv,map_zero,sub_zero]
  by_cases hw : x.target + v = 0
  · refine fast x (x.finish none ?_)
    rw [x.linear_fiber h,hw]
    ext g
    exact iff_of_false id (fun h0 => hv ((N.action.bijective g).1
      (Eq.trans h0 (map_zero _).symm)))
  exact Cut.rename (vectorImage N (simple_linear (dataOf x) hi) v (x.target+v) hv hw
    f δ lay D j hj send) (x.linear_fiber h).symm

include hi lay hj in
def leafImage (l : List (Cut.Probe K)) (sol : Group.IsSolvable (Cut.joint l)) :
    Cut.Plan R fee x.solutions (finrank (ZMod p) N.V) := by
  cases h : x.origin with
  | some v => exact principalImage x hi f δ lay D j hj send h
  | none =>
    exact fast x (nonprincipal x (simple_linear (dataOf x) hi) (x.origin_none h)
      _ (joint_subgroup j hj l sol))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

