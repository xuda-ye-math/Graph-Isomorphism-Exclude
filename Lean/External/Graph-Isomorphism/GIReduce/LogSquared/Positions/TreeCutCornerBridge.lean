module

public import GIReduce.LogSquared.Positions.TreeCutCornerCyclic

@[expose] public section

/-!
# The paired fibre plan no longer asks for a decomposition of any translated layer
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
local notation "A₀" => bridgeTask v B π η

variable [Fintype Y] [DecidableEq Y] (A : Domain (bridge π η) X)

def everyGrade : Decomposition v P ι D B π η := by
  letI := Finite.of_injective _ A.faithful
  exact fun g => cyclicGrades A₀ v.q.x (movedTarget v g)

variable (l : List I) (hl : ∀ i, i ∈ l) (hp : IsPGroup p π.ker)
    (u : Supply (ZMod p) (bridge π η))
    (tools : bridgeTools v P ι D B π η (everyGrade v P ι D B π η A))
    (s : Seeds (bridge π η))

def cornerFibre : FibrePlan v P ι D B π η :=
  gradedFibre v P ι D B π η (everyGrade v P ι D B π η A) A l hl hp u tools s

end Cut

end Mixed
end GI.LogSquared.Positions
end

