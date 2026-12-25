module

public import GIReduce.LogSquared.Positions.TreePassiveEight

@[expose] public section

/-!
# Propagate the square budget and bound the actual final enumeration
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}

variable [Fintype Y] (v : Instance p Y z) (P : Panel z') (D : Projection v P C)
    (main : CFSG) (h : Gap (named v.P.L v.q.incl) ⊤ z.t)
    (r : InRound t C W j v.P)

include h r main D

theorem Projection.advance (ht : z'.t = t) : InRound t C W (j+1) P := by
  apply And.intro ht
  apply quota_step r.2
  rw [← r.1]
  exact D.bound v P main h P.term D.matrices

theorem Projection.finalSize (ht : 0 < t) (hj : j+1 = 8) :
    (∑ i, P.u i) ≤ (C * Named.orderRate)^8 * W := by
  have hs := D.bound v P main h P.u D.orders
  rw [r.1] at hs
  have hl := quota_step r.2 hs
  rw [hj] at hl
  exact quota_eight ht hl

omit h r main D in
theorem Instance.silent_gap (E : Envelope Y) [Group.IsSolvable E.image] (hv : E.Allows v)
    (g : Gap (named v.P.L v.q.incl) (perm v.q.incl).toPerm.ker z.t) :
    Gap (named v.P.L v.q.incl) ⊤ z.t := by
  let _ : Group.IsSolvable (perm v.q.incl).toPerm.range :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hv.2.2)
  exact absolute _ _ _ g

end Passive

end Mixed
end GI.LogSquared.Positions
end

