module

public import GIMachine.First.Atom.Prime.Period
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-!
# Cancelling one copy of the smallest prime as factors arrive

After processing a product m the live data are its least factor p
and the power g^(m/p). Raising the latter to p recovers g^m. When
the new least prime comes from the incoming period, the division
can be made on that small period before the power is updated.
-/

namespace GI.RAM.First.Atom.Prime

open GI.Faithful (Perm)

def combine (p q : ℕ) :=
  if p = 1 then q else if q = 1 then p else if p ≤ q then p else q

theorem combine_cases (p q : ℕ) : combine p q = p ∨ combine p q = q := by
  unfold combine
  split_ifs <;> simp

theorem combine_eq (m k : ℕ) : combine m.minFac k.minFac = (m*k).minFac := by
  by_cases hm : m = 1
  · simp [hm,combine]
  by_cases hk : k = 1
  · simp [hk,combine,hm]
  have h := Nat.minFac_prime (show m*k ≠ 1 from fun e => hm (Nat.eq_one_of_dvd_one ⟨k,e.symm⟩))
  have hm' := (Nat.minFac_prime hm).two_le
  have hk' := (Nat.minFac_prime hk).two_le
  have a := Nat.minFac_le_of_dvd hm' ((Nat.minFac_dvd m).trans (dvd_mul_right m k))
  have b := Nat.minFac_le_of_dvd hk' ((Nat.minFac_dvd k).trans (dvd_mul_left k m))
  unfold combine
  rcases h.dvd_mul.mp (Nat.minFac_dvd (m*k)) with h₁ | h₂
  · have := Nat.minFac_le_of_dvd h.two_le h₁
    split_ifs <;> omega
  · have := Nat.minFac_le_of_dvd h.two_le h₂
    split_ifs <;> omega

variable {n : ℕ} (g : Perm n)

theorem small (i : ℕ) : (product g i).minFac ≤ n+1 := by
  induction i with
  | zero => simp [product]
  | succ i ih =>
    let k := period (g ^ product g i) i
    change (product g i * k).minFac ≤ n+1
    rw [← combine_eq]
    rcases combine_cases (product g i).minFac k.minFac with e | e
    · exact e.le.trans ih
    exact e.le.trans ((Nat.minFac_le (period_pos _ _)).trans (period_le _ _))

def reduced (m : ℕ) := g ^ (m / m.minFac)

theorem recover (m : ℕ) : reduced g m ^ m.minFac = g ^ m := by
  rw [reduced,← pow_mul,Nat.div_mul_cancel (Nat.minFac_dvd m)]

def adjust (h : Perm n) (p k q : ℕ) := if p = q then h^k else (h^p)^(k/q)

theorem adjust_eq (m k : ℕ) :
    adjust (reduced g m) m.minFac k (m*k).minFac = reduced g (m*k) := by
  rw [adjust]
  split
  · rename_i he
    rw [reduced,reduced,← he,Nat.mul_div_right_comm (Nat.minFac_dvd m),pow_mul]
  · rename_i he
    have eq : (m*k).minFac = k.minFac := by
      rw [← combine_eq] at he ⊢
      exact (combine_cases _ _).resolve_left (Ne.symm he)
    rw [recover,reduced,eq,Nat.mul_div_assoc _ (Nat.minFac_dvd k),pow_mul]

end GI.RAM.First.Atom.Prime
