module

public import GIReduce.Auxiliary.SingleExponential.SmallTable.Plan
public import GIReduce.Table.Label.InducedPrice

@[expose] public section

/-!
# Cost for arbitrary row counts

All local work and all ordered requests have polynomial bounds in
the table size and the supplied power of two. In every request the
additional fixed letter doubles that power of two.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Tables.SingleExponential

open GI.Faithful GI.Position GI.Position.Batches

namespace Plan

open GI.Tables.Fixed GI.Tables.Label

theorem allowance_eq (s : ℕ) : allowance s 0 = (2 ^ s) ^ 3 := by
  rw [allowance,Nat.mul_zero,Nat.add_zero,Nat.mul_comm 3,Nat.pow_mul]

variable {G : Type} [Group G] {s : ℕ} (R : Numbered s s G) (t : Tables.Input G)

def price := (16 + t.measure R + t.measure R + s^2 + (s+1)*s + R.gens.length +
    s^2 + s^2 + t.rows + t.rows) * (2^s)^3

theorem price_eq :
    Label.Orbit.basis (Scope.self R) rates t ((s+1)*s) t.rows * allowance s 0 =
      price R t := by
  rw [allowance_eq,Label.Orbit.basis,show rates.operation = 1 by rfl,pow_one]
  rfl

variable (hs : 1 ≤ s) (f : Replies R rates t)

theorem within :
    Query.Within (fun q => q.val.measure R) f (command R t hs)
      ⟨price R t ^ 46,price R t ^ 43,price R t ^ 26⟩ :=
  Label.Orbit.solve_within (Scope.self R) rates t hs t.action (positive hs)
    (.listed (order R)) (kernel R t) (cells R t) f (price_eq R t).le (small R t)

theorem degree (q : rates.Request R t) (hq : q ∈ (command R t hs).requests f) :
    q.val.problem.q + q.val.problem.q * (s + q.val.extra.degree) = 1 + s := by
  obtain ⟨h₁,h₂⟩ := ordinary R t hs f q hq
  rw [h₁,h₂,one_mul]
  rfl

theorem budget (q : rates.Request R t) (hq : q ∈ (command R t hs).requests f) :
    2 ^ (q.val.problem.q + q.val.problem.q * (s + q.val.extra.degree)) = 2 * 2 ^ s := by
  rw [degree R t hs f q hq,pow_add,pow_one]

end Plan

end GI.Tables.SingleExponential
