module

public import GIE.Model.Bound
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The same program in the unpadded form of the running-time bound -/

namespace GIE

open GI

theorem short_budget (a c : ℕ) {n h : ℕ} (hn : 2 ≤ n) (hh : 3 ≤ h) :
    LogSquaredBudget a c n h ≤ h^(9*a*Nat.log 2 h) * n^(2*c) := by
  have l := Nat.log_pos (b := 2) (by decide) (show 2 ≤ h by omega)
  have t := Nat.lt_pow_succ_log_self (b := 2) (by decide) h
  have d : Nat.clog 2 (h+2) ≤ 3*Nat.log 2 h := by
    apply Nat.clog_le_of_le_pow
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (Nat.log 2 h).succ + 1 ≤ 3 * Nat.log 2 h by omega))
    rw [pow_succ]
    omega
  apply Nat.mul_le_mul
  · calc
      2^(a*(Nat.clog 2 (h+2))^2)
          ≤ 2^(a*(3*Nat.log 2 h)^2) := Nat.pow_le_pow_right (by decide)
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d _))
      _ = (2 ^ Nat.log 2 h)^(9*a*Nat.log 2 h) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
  · rw [pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_two]
    have := Nat.mul_le_mul_right n hn
    omega

theorem FullBound.short {p : RAM.Program} {a c : ℕ} (b : GIE.FullBound p a c)
    (n h r s : ℕ) (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s)) (input : Bits)
    (hn : 2 ≤ n) (hh : 3 ≤ h) (hr : r ≤ n) (hs : s ≤ n)
    (eg : ExcludesCliqueSubdivision G h) (eh : ExcludesCliqueSubdivision H h)
    (enc : PairEncoding G H input) :
    GIE.FullAnswers p G H input (h^(9*a*Nat.log 2 h) * n^(2*c)) := by
  obtain ⟨z,u,v⟩ := b n h r s G H input hh hr hs eg eh enc
  exact ⟨z,u,v.mono (short_budget a c hn hh)⟩

end GIE
