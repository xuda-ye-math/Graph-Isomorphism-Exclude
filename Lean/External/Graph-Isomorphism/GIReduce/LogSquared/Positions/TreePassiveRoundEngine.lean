module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSwitch

@[expose] public section

/-!
# Local data required to run a frame and convert its residual subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}
variable {R : Encoding p} [Fintype Y] [DecidableEq Y]

abbrev ChildCodes (R : Encoding p) (v : Instance p Y z) (D : Setup v) :=
  ∀ i : (D.front v).Job, (D.next v i).d ≤ v.d → (D.next v i).P.rank < v.P.rank →
    0 < (D.next v i).d → R (D.next v i)


abbrev ProductPlans (R : Encoding p) (C : ℕ) (v : Instance p Y z) :=
  z.M < v.active → ∀ w : Instance p Y z, w.P = v.P → w.d = v.d →
    Group.IsSolvable (perm w.q.incl).toPerm.range →
    Gap (named w.P.L w.q.incl) ⊤ z.t → Bases w → Switch R w C

abbrev Engine (R : Encoding p) (C : ℕ) :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}
    (v : Instance p Y z), 0 < v.d → R v →
      Σ D : Setup v, D.Routines v × ChildCodes R v D × ProductPlans R C v

abbrev RoundSolver (R : Encoding p) (C t W j : ℕ) :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits} (v : Instance p Y z),
    Group.IsSolvable (perm v.q.incl).toPerm.range → Bases v →
    (0 < v.d → R v) → InRound t C W j v.P →
    (j = 8 → v.active ≤ (C * Named.orderRate)^8 * W) → v.Certificate

end Passive

end Mixed
end GI.LogSquared.Positions
end

