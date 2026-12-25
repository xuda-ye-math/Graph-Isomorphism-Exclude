module

public import GIReduce.LogSquared.Positions.TreeCutGradeCover

@[expose] public section

/-!
# Join all translated grade schedules into the paired fibre plan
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

def movedTarget (g : v.q.H) := (v.q.task.move g 1).symm v.q.y

abbrev Decomposition := ∀ g : v.q.H,
  Graded (cyclicCover A₀) v.q.x (movedTarget v g) p

variable (b : Decomposition v P ι D B π η)

def bridgeNetwork (g : v.q.H) : Network p φ₀ :=
  gradesNet φ₀ (cyclicCover A₀) v.q.x (movedTarget v g) (b g)

abbrev bridgeTools :=
  ∀ g, ∀ t, GradeTools (b g t) (bridge π η)

variable [Fintype Y] [DecidableEq Y] (A : Domain (bridge π η) X)
    (l : List I) (hl : ∀ i, i ∈ l) (hp : IsPGroup p π.ker)
    (u : Supply (ZMod p) (bridge π η)) (tools : bridgeTools v P ι D B π η b)
    (s : Seeds (bridge π η))

def bridgeGrade (g : v.q.H) :
    On (bridgeNetwork v P ι D B π η b g)
      (mixedSet (A₀).action v.q.C v.q.x (movedTarget v g)) v.d := by
  letI : ∀ i, Fintype (D i).position := fun i => (D i).table
  letI := Finite.of_injective _ A.faithful
  letI := comparisonEq v P ι D B π η
  let a := completeGrades φ₀ A l hl (forward_primary π η hp) (MonoidHom.id _) injective_id
    u (cyclicCover A₀) v.q.x (movedTarget v g) (b g) (tools g) s
  exact rename (widen a v.q.size.le) (cyclic_labels A₀ _ _)

local notation "grades₁" => bridgeNetwork v P ι D B π η b

def gradedFibre : FibrePlan v P ι D B π η where
  Job := (collect grades₁).Key
  dim := (collect grades₁).cost
  value := (collect grades₁).reply
  task := (collect grades₁).task
  bases := (collect grades₁).bases
  scalar := (collect grades₁).scalar
  plan g := (includePlan grades₁ g
    (bridgeGrade v P ι D B π η b A l hl hp u tools s g)).program
  budget r g := (includePlan grades₁ g
    (bridgeGrade v P ι D B π η b A l hl hp u tools s g)).bound r

end Cut

end Mixed
end GI.LogSquared.Positions
end

