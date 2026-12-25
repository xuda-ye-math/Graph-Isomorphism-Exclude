module

public import GIReduce.LogSquared.Positions.TreePassiveJointPrice

@[expose] public section

/-!
# Eight changes cancel the initial width multiplier
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}

def quota (t C W j : ℕ) := (C * Named.orderRate)^j * (t^8 * W)

def InRound (t C W j : ℕ) (P : Panel z) :=
  z.t = t ∧ t^j * P.score ≤ quota t C W j

theorem Panel.initial (P : Panel z) (ht : z.r ≤ z.t^8)
    (hs : (∑ i, finrank (P.L.E i) (P.L.V i) * Nat.clog 2 (Nat.card (P.L.E i))) ≤ W) :
    InRound z.t C W 0 P :=
  ⟨rfl,by simpa only [quota,pow_zero,one_mul] using
    (P.entry hs).trans (Nat.mul_le_mul_right W ht)⟩

theorem InRound.drop {P : Panel z} (h : InRound t C W j P) (B : Finset P.I) :
    InRound t C W j (P.without B) :=
  ⟨h.1,(Nat.mul_le_mul_left _ (P.score_le B)).trans h.2⟩

theorem quota_step {x y : ℕ} (h : t^j * x ≤ quota t C W j)
    (hs : t*y ≤ C * Named.orderRate * x) : t^(j+1) * y ≤ quota t C W (j+1) := by
  rw [pow_succ,mul_assoc]
  refine (Nat.mul_le_mul_left _ hs).trans ?_
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ h).trans_eq ?_
  rw [quota,quota,pow_succ]
  ring

theorem quota_eight {x : ℕ} (ht : 0 < t) (h : t^8 * x ≤ quota t C W 8) :
    x ≤ (C * Named.orderRate)^8 * W := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos ht : 0 < t^8)
  rw [mul_left_comm]
  exact h

end Passive

end Mixed
end GI.LogSquared.Positions
end

