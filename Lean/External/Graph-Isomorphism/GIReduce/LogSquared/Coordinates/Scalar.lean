module

public import GIReduce.LogSquared.Coordinates.MatchTable
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Adjust

@[expose] public section

/-!
# A numbered fourth-power table followed by the original scalar test
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine.Frame GI.FiniteAlgebra.Transport
attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

namespace MatchTable

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F)) (x : N.VectorPair)

abbrev table : Table N.G (Fin (Fintype.card A.I)) :=
  entries A.numbered (N.powerOver F x.source) (N.powerOver F x.target)

theorem table_compatible : Compatible A.numbered.labels (table A x) :=
  compatible A.numbered _ _

theorem power_match (g : N.G) :
    g ∈ Matches A.numbered.labels (table A x) ↔
      N.power (N.action.act g x.source) = N.power x.target := by
  rw [table,match_iff,N.actionOver_power,N.powerOver_iff]

theorem includes : x.solutions ⊆ Matches A.numbered.labels (table A x) :=
  fun g hg => (power_match A x g).mpr (congrArg _ hg)

theorem projective :
    Matches A.numbered.labels (table A x) ⊆ N.projectiveSet x.source x.target :=
  fun g hg => (N.projective_mem _ _ g).mpr (N.power_annihilator ((power_match A x g).mp hg))

theorem recover [DecidableEq P] (hs : N.action.Simple) (a : N.Raw)
    (ha : answers a = Matches A.numbered.labels (table A x)) :
    x.Good (Coordinate.adjust hs x a).data :=
  Coordinate.adjust_good hs x a (ha.symm ▸ includes A x) (ha.symm ▸ projective A x)

end MatchTable
end

end GI.LogSquared.Coordinates

