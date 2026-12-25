module

public import GIReduce.LogSquared.Positions.TreePassiveRoundObservedPrice

@[expose] public section

/-!
# Charge the initial family using the per-position order and period bounds
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

def Panel.bits (P : Panel z) (i : P.I) :=
  finrank (P.L.E i) (P.L.V i) * Nat.clog 2 (Nat.card (P.L.E i))

structure InitialBounds (P : Panel z) (C : ℕ) : Prop where
  size : ∀ i, P.u i ≤ C*z.t^7*P.bits i
  period : ∀ i, P.w i ≤ P.bits i

private theorem initial_area {A r t W C : ℕ} (hs : A ≤ C*t^7*W)
    (ht : t^7*(t+1) ≤ 512*r) : A * (r*(t+1)) ≤ C*512*r^2*W := by
  calc
    _ ≤ C*t^7*W * (r*(t+1)) := Nat.mul_le_mul_right _ hs
    _ = C*r*W*(t^7*(t+1)) := by ring
    _ ≤ C*r*W*(512*r) := Nat.mul_le_mul_left _ ht
    _ = _ := by ring

variable {C : ℕ} (v : Instance p Y z) (h : InitialBounds v.P C)
include h

omit [Fintype Y] [DecidableEq Y] in
theorem initial_charge (a : v.Tuned) (ht : z.t = eighth z.r) :
    v.area ≤ C*512*z.r^2*v.P.widthSum := by
  have hl : v.active ≤ C*z.t^7*v.P.widthSum := by
    change _ ≤ C*z.t^7*∑ i, v.P.bits i
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h.size i
  obtain ⟨ht',hu⟩ := eighth_bounds a.1
  rw [← ht] at ht' hu
  exact initial_area hl (eighth_products ht' hu (le_refl _)).2.1

omit [Fintype Y] [DecidableEq Y] in
theorem initial_weight : v.weight 0 ≤ v.d^2 * 2^(2*v.P.widthSum) := by
  unfold Instance.weight mass
  rw [zero_add,← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => h.period i)))

end Passive

end Mixed
end GI.LogSquared.Positions
end

