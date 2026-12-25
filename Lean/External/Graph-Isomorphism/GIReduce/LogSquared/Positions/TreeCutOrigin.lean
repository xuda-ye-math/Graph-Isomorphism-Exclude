module

public import GIReduce.LogSquared.Positions.TreeCutProbeRestrict

@[expose] public section

/-!
# A principal affine fibre needs at most one positive-rank simple request
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Service GI.Vector.Affine GI.Vector.Affine.Search
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (x : Job N)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (A : Node N.G (Fintype.card P))

open GI.LogSquared.Classical.Natural
variable {K Q : Type} [Group K] {R : Q → Type} {fee : Q → ℕ}
    (j : N.G →* K) (hj : Function.Injective j)

def fast (r : x.Reply) : Plan R fee x.solutions (finrank (ZMod p) N.V) := by
  let L := N.domain
  refine ⟨.done ⟨retain L.ρ L.points r.answer,?_,?_⟩,fun _ => Nat.zero_le _⟩
  · exact (retain_correct L.ρ L.points L.faithful L.covers r.answer).trans r.correct
  · intro t ht
    obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp ht
    exact (compressWith_order (GI.Sift.fastMember_correct L.ρ L.faithful L.points L.covers)
      z.generators).trans (Subgroup.card_le_card_group _)

variable (hi : InnerIrreducible (projective (genuine N.action)) (MonoidHom.id N.G))

def principalPlan (leaf : Simple (ZMod p) K R fee 1)
    {v : N.V} (h : x.origin = some v) :
    Plan R fee x.solutions (finrank (ZMod p) N.V) := by
  letI := N.coords.decEq
  letI : FiniteDimensional (ZMod p) N.V := Module.Finite.of_finite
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
  exact rename (simpleVector N.action v (x.target+v) N.domain N.coords j hj hi leaf)
    (x.linear_fiber h).symm

def leafPlan (leaf : Simple (ZMod p) K R fee 1) (l : List (Probe K))
    (sol : Group.IsSolvable (joint l)) :
    Plan R fee x.solutions (finrank (ZMod p) N.V) := by
  cases h : x.origin with
  | some v => exact principalPlan x j hj hi leaf h
  | none =>
    exact fast x (nonprincipal x (simple_linear (dataOf x) hi) (x.origin_none h)
      _ (joint_subgroup j hj l sol))

end Cut

end Mixed
end GI.LogSquared.Positions
end

