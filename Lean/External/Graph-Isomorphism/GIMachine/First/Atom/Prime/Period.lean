module

public import GIMachine.First.Scan.Permutations
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section

/-!
# Factoring the order by fixing one point at a time

The product here describes the invariant and is never stored by the
machine. At point i, take the period under the current power and raise
that power to the period. Previously fixed points remain fixed. Every
partial product divides the order, so the final product is exact.
-/

namespace GI.RAM.First.Atom.Prime

open GI.Faithful (Perm)

variable {n : ℕ} (g : Perm n)

noncomputable def period (i : ℕ) :=
  if h : i < n then Function.minimalPeriod g ⟨i,h⟩ else 1

theorem fixes (x : Fin n) (k : ℕ) :
    (g^k) x = x ↔ period g x.val ∣ k := by
  rw [period,dite_eq_left x.isLt,Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

theorem period_dvd (i : ℕ) : period g i ∣ orderOf g := by
  by_cases h : i < n
  · apply (fixes g ⟨i,h⟩ _).mp
    rw [pow_orderOf_eq_one]
    rfl
  rw [period,dite_eq_right h]
  exact one_dvd _

theorem period_pos (i : ℕ) : 0 < period g i :=
  Nat.pos_of_dvd_of_pos (period_dvd g i) (orderOf_pos g)

theorem period_le (i : ℕ) : period g i ≤ n+1 := by
  rw [period]
  split
  · exact (Function.minimalPeriod_le_card.trans (Fintype.card_fin n).le).trans (Nat.le_succ n)
  · omega

noncomputable def product : ℕ → ℕ
  | 0 => 1
  | j+1 => let m := product j
           m * period (g^m) j

theorem divides (i : ℕ) : product g i ∣ orderOf g := by
  induction i with
  | zero => exact one_dvd _
  | succ i ih =>
    have h := period_dvd (g ^ product g i) i
    rw [orderOf_pow_of_dvd (Nat.pos_of_dvd_of_pos ih (orderOf_pos g)).ne' ih] at h
    exact (Nat.dvd_div_iff_mul_dvd ih).mp h

theorem positive (i : ℕ) : 0 < product g i :=
  Nat.pos_of_dvd_of_pos (divides g i) (orderOf_pos g)

theorem fixes_prefix (i : ℕ) (x : Fin n) (h : x.val < i) : (g ^ product g i) x = x := by
  induction i with
  | zero => omega
  | succ i ih =>
    change (g ^ (product g i * period (g ^ product g i) i)) x = x
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he | hl
    · rw [pow_mul,fixes,he]
    rw [fixes]
    exact ((fixes _ _ _).mp (ih hl)).trans (dvd_mul_right _ _)

theorem product_eq : product g n = orderOf g := by
  refine Nat.dvd_antisymm (divides g n) (orderOf_dvd_of_pow_eq_one ?_)
  exact Equiv.ext fun x => fixes_prefix g n x x.isLt

end GI.RAM.First.Atom.Prime
