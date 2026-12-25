module

public import GIReduce.LogSquared.Positions.TreeCutCornerChoices

@[expose] public section

/-!
# A primary comparison has a fibre plan of additive dimension at every translate
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Passive GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module GI.Service
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree Subgroup
variable {p : ℕ} [Fact p.Prime] {Y Q I : Type} {z : Limits}
    (v : Instance p Y z) [Group Q] (P : ∀ M : minima Q, Power M)
    [Fintype I] (ι : I → Index P)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    {X N W : Type} [Group N] [DecidableEq N] [Group.IsSolvable N] [Group W]
    [Fintype X] [DecidableEq X]
    (B : Subgroup v.q.H) (π : B →* W) (η : Paired.product D N →* W)
variable [Fintype Y] [DecidableEq Y] (A : Domain (bridge π η) X)
    (hp : IsPGroup p π.ker)

/-- Existence at the request level. The choices of bases, invariant
spaces and generators in this definition carry no bit operation bound. -/
def primaryFibre : FibrePlan v P ι D B π η := by
  letI := Finite.of_injective _ A.faithful
  exact cornerFibre v P ι D B π η A Finset.univ.toList (fun i => by simp) hp
    (finiteSupply (ZMod p) (bridge π η)) (fun _ _ _ => finiteTools _ _) (shortSeeds _)

theorem primary_budget (r : ∀ j, (primaryFibre v P ι D B π η A hp).value j) (g : v.q.H) :
    ((((primaryFibre v P ι D B π η A hp).plan g).requests r).map
      (primaryFibre v P ι D B π η A hp).dim).sum ≤ v.d :=
  (primaryFibre v P ι D B π η A hp).budget r g

end Cut

end Mixed
end GI.LogSquared.Positions
end

