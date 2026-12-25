module

public import GIReduce.LogSquared.Positions.TreeCutBridge

@[expose] public section

/-!
# A paired comparison on a cyclic source of dimension at most one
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
    [Fintype I] [DecidableEq I] (ι : I → Index P)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    {X N W : Type} [Group N] [DecidableEq N] [Group.IsSolvable N] [Group W]
    [Fintype X] [DecidableEq X]
    (B : Subgroup v.q.H) (π : B →* W) (η : Paired.product D N →* W)
local notation "φ₀" => forward π η
local notation "A₀" => bridgeTask v B π η

variable [Fintype Y] [DecidableEq Y] (U : Bases v) (A : Domain (bridge π η) X)
    (l : List I) (hl : ∀ i, i ∈ l) (hp : IsPGroup p π.ker)
    (s : Splitter v.q.F) (z₀ : Supply v.q.F (bridge π η))
    (u : Supply (ZMod p) (bridge π η))
    (thin : finrank v.q.F (rowSpan v.q.F (cyclicRows U.coeff v.q.x)) ≤ 1)

def thinTranslates : Translates v P ι D B π η v.q.F := by
  letI : ∀ i, Fintype (D i).position := fun i => (D i).table
  letI := Finite.of_injective _ A.faithful
  letI := comparisonEq v P ι D B π η
  letI := U.eqField v
  letI := charP_of_injective_algebraMap (algebraMap (ZMod p) v.q.F).injective p
  intro g
  exact widen (reduceThin φ₀ A l hl (forward_primary π η hp) z₀ u s (MonoidHom.id _)
    injective_id A₀ U.coeff v.q.x ((v.q.task.move g 1).symm v.q.y) thin) v.q.size.le

def thinPlan : FibrePlan v P ι D B π η :=
  installSlots v P ι D B π η U.field
    (thinTranslates v P ι D B π η U A l hl hp s z₀ u thin)

end Cut

end Mixed
end GI.LogSquared.Positions
end

