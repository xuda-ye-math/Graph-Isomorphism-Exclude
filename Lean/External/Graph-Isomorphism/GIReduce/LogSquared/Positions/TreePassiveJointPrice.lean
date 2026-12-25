module

public import GIReduce.LogSquared.Positions.TreePassiveScore

@[expose] public section

/-!
# Price all new positions using one simple product quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    (v : Instance p Y z) (P : Panel z') {C : ℕ}

/-- Separate projections could count the same simple section once per position. -/
structure Projection (C : ℕ) where
  group : Subgroup v.q.H
  T : P.I → Type
  [groups : ∀ i, Group (T i)]
  [finite : ∀ i, Finite (T i)]
  [simple : ∀ i, IsSimpleGroup (T i)]
  [perfect : ∀ i, Group.IsPerfect (T i)]
  map : group →* ∀ i, T i
  onto : Function.Surjective map
  matrices : ∀ i, P.term i ≤ C * Nat.clog 2 (Nat.card (T i))
  orders : ∀ i, P.u i ≤ C * Nat.clog 2 (Nat.card (T i))

attribute [instance] Projection.groups Projection.finite Projection.simple Projection.perfect

variable (D : Projection v P C) [Fintype Y] (main : CFSG)
    (h : Gap (named v.P.L v.q.incl) ⊤ z.t)
include h main in
theorem Projection.bound (f : P.I → ℕ)
    (hf : ∀ i, f i ≤ C * Nat.clog 2 (Nat.card (D.T i))) :
    z.t * ∑ i, f i ≤ C * Named.orderRate * v.P.score := by
  let _ : Finite v.q.H := Finite.of_injective _ v.q.injective
  let A := named v.P.L v.q.incl
  let B := A.onGroup D.group.subtype
  let _ : ∀ i, Finite (B.E i) := fun i => inferInstanceAs (Finite (v.P.L.E i))
  have hg := strict_restrict A z.t h D.group
  have H := (B.gap_price D.map main D.onto (projected B z.t D.map hg)).2
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => hf i
  rw [← Finset.mul_sum] at hb
  refine (Nat.mul_le_mul (show z.t ≤ 4*z.t+1 by omega) hb).trans ?_
  rw [mul_left_comm,mul_assoc C Named.orderRate]
  exact Nat.mul_le_mul_left _ H

end Passive

end Mixed
end GI.LogSquared.Positions
end

