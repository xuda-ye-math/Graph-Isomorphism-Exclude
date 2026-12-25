module

public import GIReduce.Bound.LogSquared.CoreSearch.Rate

@[expose] public section

/-!
# Short centralizer implementation underlying the search ledger
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.CoreSearch
noncomputable section
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Split GI.Tables GI.Tables.Fixed GI.Bound
open GI.FiniteAlgebra GI.FiniteAlgebra.PermutationProgram
open GI.FiniteAlgebra.Dispatch.Cost.Power
variable {d m n W fee : ℕ}


open GI.Service GI.Vector.Homogeneous.Split.Atoms

/-- Operational replacement for every centralizer invoked by the radical
and the socle algorithms. Equality is on lists before any further test. -/
structure Implementation (d : ℕ) where
  cut {G H X : Type} [Group G] [Group H] [Fintype X] [DecidableEq X] [DecidableEq H]
    (u : Atoms.Slice H G X) (ha : SimpleAt u.value) (hp : Group.IsPerfect (hull u.value))
    (hg : GammaHat d (hull u.value)) (l : List H) : List H
  correct {G H X : Type} [Group G] [Group H] [Fintype X] [DecidableEq X] [DecidableEq H]
    (u : Atoms.Slice H G X) (ha : SimpleAt u.value) (hp : Group.IsPerfect (hull u.value))
    (hg : GammaHat d (hull u.value)) (l : List H) :
    cut u ha hp hg l = Atoms.centralize u.D u.π u.onto u.s u.full u.t u.ker u.a ha hp hg l
  bounded {G H X : Type} [Group G] [Group H] [Fintype X] [DecidableEq X] [DecidableEq H]
    (u : Atoms.Slice H G X) (ha : SimpleAt u.value) (hp : Group.IsPerfect (hull u.value))
    (hg : GammaHat d (hull u.value)) :
    let z := markedScan u ha hp d
    max z.rounds z.peak ≤ allowance d (Fintype.card X)
  stopped {G H X : Type} [Group G] [Group H] [Fintype X] [DecidableEq X] [DecidableEq H]
    (u : Atoms.Slice H G X) (ha : SimpleAt u.value) (hp : Group.IsPerfect (hull u.value))
    (hg : GammaHat d (hull u.value)) (l : List H) : cut u ha hp hg l = fast u ha hp hg l

def implementation (main : GI.CFSG) (d : ℕ) : Implementation d where
  cut := fast
  correct := fast_eq
  bounded u ha hp hg := marked_price u ha hp hg main
  stopped _ _ _ _ _ := rfl

end
end GI.LogSquared.Wide.CoreSearch
