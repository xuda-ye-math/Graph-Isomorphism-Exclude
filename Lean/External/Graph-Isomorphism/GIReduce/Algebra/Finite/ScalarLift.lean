module

public import GIReduce.Algebra.Finite.PrimaryProduct
public import GIReduce.Algebra.Finite.Digits

@[expose] public section

/-!
# Lifting a scalar from its bounded prime-power projections

Every exponent recovered by digit search is applied to a power of the
same source lift. The Bézout merge therefore stays in its cyclic subgroup,
even when the source is noncommutative.
-/

namespace GI.FiniteAlgebra.Transport

variable {G H : Type*} [Group G] [Group H] [DecidableEq H]

def liftAt (t : ℕ) (a : G × H) (y : H) (r : ℕ) : G :=
  let u := complementAt r t
  let j := digitLog r (exponentAt r t) (a.2 ^ u) (y ^ u)
  (a.1 ^ u) ^ j

def scalarLift (s t : ℕ) (a : G × H) (y : H) : G :=
  (merge t t 1 (liftAt t a y) (smallPrimes s)).2

theorem scalarLift_mem (s t : ℕ) (a : G × H) (y : H) :
    scalarLift s t a y ∈ Subgroup.zpowers a.1 := by
  let K := Subgroup.zpowers a.1
  unfold scalarLift
  induction smallPrimes s with
  | nil => exact K.one_mem
  | cons r rs ih =>
    exact K.mul_mem (K.zpow_mem ih _) (K.zpow_mem
      (K.pow_mem (K.pow_mem (Subgroup.mem_zpowers _) _) _) _)

variable {s t : ℕ} (a : G × H) (χ : G →* H) (ha : χ a.1 = a.2)
  (ht : orderOf a.2 = t) (y : H) (hy : y ^ t = 1) [Finite H] [IsCyclic H]

include ha ht hy

theorem liftAt_correct (r : ℕ) (hr : r.Prime) :
    χ (liftAt t a y r) = y ^ complementAt r t := by
  have hn : t ≠ 0 := ht ▸ (orderOf_pos a.2).ne'
  have hx : a.2 ^ t = 1 := by rw [← ht, pow_orderOf_eq_one]
  have hg : orderOf (a.2 ^ complementAt r t) = r ^ exponentAt r t := by
    rw [projected_order hr hn _ hx, ht, exponentAt_eq hr hn]
  have hy' : (y ^ complementAt r t) ^ (r ^ exponentAt r t) = 1 := by
    rw [← pow_mul, complement_mul hr hn, hy]
  simp only [liftAt, map_pow, ha]
  exact (digitLog_correct hr.pos _ _ _ hg hy').2

theorem scalarLift_correct (hd : t ∣ s.factorial) : χ (scalarLift s t a y) = y := by
  have hn : t ≠ 0 := ht ▸ (orderOf_pos a.2).ne'
  have h₀ : χ 1 = y ^ t := (map_one χ).trans hy.symm
  obtain ⟨he, hm, hc⟩ := merge_correct t t χ 1 y (liftAt t a y) h₀ (smallPrimes s)
    (fun r hr => liftAt_correct a χ ha ht y hy r (mem_smallPrimes.mp hr).1)
  have hu : (merge t t 1 (liftAt t a y) (smallPrimes s)).1 = 1 := by
    by_contra h
    obtain ⟨r, hr, hx⟩ := Nat.exists_prime_and_dvd h
    have hr' := mem_smallPrimes.mpr ⟨hr, hr.dvd_factorial.mp (hx.trans (hm.trans hd))⟩
    exact hr.ne_one ((complement_coprime hr hn).eq_one_of_dvd (hx.trans (hc r hr')))
  rw [scalarLift, he, hu, pow_one]

end GI.FiniteAlgebra.Transport
