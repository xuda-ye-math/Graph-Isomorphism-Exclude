module

public import GIReduce.Bound.LogSquared.Intersection

@[expose] public section

/-!
# A standalone internal intersection from the same faithful driver

Enter through the second pass. Its submitted instances have not
passed the driver's fourth-power test against this external input.
Bound their degrees directly and run a fresh faithful tree for each
actual occurrence.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Whole
open GI.Faithful GI.Bound GI.LogSquaredBudget
variable {d a b c e f g k : ℕ} {p : Parameters}
    (T : GI.Enumeration.Passes p d) (hd : 5 ≤ d)
    (D : Direct (cutoff p.domains))

def answer (j : Internal d) (y : Quartic.Second p j) : y.val.Reply :=
  (((Pass.join T hd).driver D (by omega)).solve y.val).answer

def fee (j : Internal d) (y : Quartic.Second p j) : ℕ :=
  (((Pass.join T hd).driver D (by omega)).solve y.val).tree.cost

def reply (j : Internal d) : j.Reply := (T.whole j).run (answer T hd D j)

def cost (j : Internal d) : ℕ := (T.whole j).totalCost (answer T hd D j) (fee T hd D j)

theorem correct (ok : T.Correct) (j : Internal d) : j.Good (reply T hd D j) := by
  apply ok.whole
  intro y _
  exact Expansion.correct D y.val (Pass.join T hd) (by omega) (Pass.correct T hd ok)

def childPower (p : Parameters) := 2 + (p.domains.domain.param + p.domains.domain.size)

theorem child {v : ℕ} (j : Internal d)
    (h : Second p.domains d j.measure j.logOrder v) :
    v ≤ (d+j.measure+2)^childPower p := by
  have hs : j.logOrder+1 ≤ (d+j.measure+2)^2 :=
    Nat.succ_le_of_lt (j.logOrder_le_measure.trans_lt
      (Nat.pow_lt_pow_left (by omega) (by decide)))
  have hl : Nat.clog 2 j.measure + 1 ≤ d+j.measure+2 := by
    have he : Nat.clog 2 j.measure ≤ j.measure := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    omega
  rw [childPower,pow_add,pow_add]
  exact h.trans (Nat.mul_le_mul hs (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_left hl _)))

theorem lift_rate {i l u m n : ℕ} (h : m ≤ (n+2)^u) :
    LogSquaredBudget i l m d ≤ LogSquaredBudget i ((u+2)*l) n d := by
  rw [LogSquaredBudget.scale,LogSquaredBudget.scale,pow_mul (n+2)]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [pow_add]
  have h₁ : 1 ≤ (n+2)^u := Nat.one_le_pow _ _ (by omega)
  have h₂ := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 2
  exact (by omega : m+2 ≤ (n+2)^u * 2^2).trans (Nat.mul_le_mul_left _ h₂)

end GI.LogSquared.Whole
end
