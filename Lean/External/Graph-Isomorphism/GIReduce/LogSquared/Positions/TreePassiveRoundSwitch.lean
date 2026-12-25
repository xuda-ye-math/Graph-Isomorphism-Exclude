module

public import GIReduce.LogSquared.Positions.TreePassiveRoundBound

@[expose] public section

/-!
# Heterogeneous child presentations for changes of product
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}

abbrev Encoding (p : ℕ) [Fact p.Prime] :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}, Instance p Y z → Type 1

/-- The new matrices and passive permutations can live on different domains.
The child comparison need only act on its embedded subgroup. -/
structure Landing (R : Encoding p) (v : Instance p Y z) (C : ℕ) where
  points : Type
  [fin : Fintype points]
  [eq : DecidableEq points]
  limits : Limits
  child : Instance p points limits
  threshold : limits.t = z.t
  [solvable : Group.IsSolvable (perm child.q.incl).toPerm.range]
  change : Projection v child.P C
  bases : Bases child
  code : 0 < child.d → R child

attribute [instance] Landing.fin Landing.eq Landing.solvable

/-- The change restores the complete cyclic answer from a dialogue.
Read the prime dimensions directly from its child questions. -/
structure Switch (R : Encoding p) (v : Instance p Y z) (C : ℕ) where
  Job : Type
  next : Job → Landing R v C
  plan : Query (fun j => (next j).child.Output) v.Certificate
  bound : ℕ
  total : ∀ f, ((plan.requests f).map fun j => (next j).child.d).sum ≤ 2^bound * v.d
  small : ∀ f j, j ∈ plan.requests f → (next j).child.d ≤ v.d

end Passive

end Mixed
end GI.LogSquared.Positions
end

