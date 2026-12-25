module

public import GIReduce.Algebra.Finite.RootChain

@[expose] public section

/-!
# Combining partial preimages by Bézout's identity

The scalar lift already handles the exponent `m`. For each prime divisor
`r` of `m`, add a lift for the exponent `N / r^v_r(N)`. Their gcd is one.
Folding the extended Euclidean algorithm combines these lifts without
factoring the remaining part of `N` or explicitly constructing a CRT basis.
-/

namespace GI.FiniteAlgebra

def complementAt (r N : ℕ) := N / r ^ exponentAt r N

theorem complement_coprime {r N : ℕ} (hr : r.Prime) (hn : N ≠ 0) :
    r.Coprime (complementAt r N) := by
  rw [complementAt, exponentAt_eq hr hn]
  exact Nat.coprime_ordCompl hr hn

theorem complement_mul {r N : ℕ} (hr : r.Prime) (hn : N ≠ 0) :
    complementAt r N * r ^ exponentAt r N = N := by
  rw [complementAt, exponentAt_eq hr hn]
  exact Nat.div_mul_cancel (Nat.ordProj_dvd N r)

def relevant (m : ℕ) : List ℕ := m.primeFactorsList.dedup

theorem mem_relevant {m r : ℕ} (hm : m ≠ 0) : r ∈ relevant m ↔ r.Prime ∧ r ∣ m := by
  rw [relevant, List.mem_dedup, Nat.mem_primeFactorsList hm]

theorem relevant_length {m : ℕ} (hm : m ≠ 0) : (relevant m).length ≤ m := by
  have hs : relevant m ⊆ (List.range m).map Nat.succ := by
    intro r hr
    obtain ⟨hp, hd⟩ := (mem_relevant hm).mp hr
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd
    have := hp.pos
    exact List.mem_map.mpr ⟨r-1, List.mem_range.mpr (by omega), by omega⟩
  simpa using (show (relevant m).Nodup from List.nodup_dedup _).length_le_of_subset hs

variable {G H : Type*} [Group G] [Group H]

def combine (u v : ℕ × G) : ℕ × G :=
  (Nat.gcd u.1 v.1, u.2 ^ Nat.gcdA u.1 v.1 * v.2 ^ Nat.gcdB u.1 v.1)

theorem combine_correct (f : G →* H) (y : H) (u v : ℕ × G)
    (hu : f u.2 = y ^ u.1) (hv : f v.2 = y ^ v.1) :
    f (combine u v).2 = y ^ (combine u v).1 := by
  simp only [combine, map_mul, map_zpow, hu, hv]
  rw [← zpow_natCast y u.1, ← zpow_natCast y v.1, ← zpow_mul, ← zpow_mul, ← zpow_add,
    ← Nat.gcd_eq_gcd_ab, zpow_natCast]

def merge (m N : ℕ) (x : G) (lift : ℕ → G) : List ℕ → ℕ × G
  | [] => (m, x)
  | r :: rs => combine (merge m N x lift rs) (complementAt r N, lift r)

theorem merge_correct (m N : ℕ) (f : G →* H) (x : G) (y : H) (lift : ℕ → G)
    (hx : f x = y ^ m) (rs : List ℕ)
    (hl : ∀ r ∈ rs, f (lift r) = y ^ complementAt r N) :
    let u := merge m N x lift rs
    f u.2 = y ^ u.1 ∧ u.1 ∣ m ∧ ∀ r ∈ rs, u.1 ∣ complementAt r N := by
  induction rs with
  | nil => exact ⟨hx, dvd_refl _, fun r h => False.elim (List.not_mem_nil h)⟩
  | cons r rs ih =>
    obtain ⟨hw, hd, hc⟩ := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    rw [merge]
    let w := merge m N x lift rs
    have h₁ := Nat.gcd_dvd_left w.1 (complementAt r N)
    refine ⟨combine_correct f y _ _ hw (hl r List.mem_cons_self), h₁.trans hd, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.gcd_dvd_right _ _
    · exact h₁.trans (hc t ht)

theorem merge_lifts {m N : ℕ} (hm : m ≠ 0) (hn : N ≠ 0) (f : G →* H) (x : G)
    (y : H) (lift : ℕ → G) (hx : f x = y ^ m)
    (hl : ∀ r, r.Prime → r ∣ m → f (lift r) = y ^ complementAt r N) :
    f (merge m N x lift (relevant m)).2 = y := by
  obtain ⟨he, hd, hc⟩ := merge_correct m N f x y lift hx (relevant m)
    (fun r hr => hl r ((mem_relevant hm).mp hr).1 ((mem_relevant hm).mp hr).2)
  have hu : (merge m N x lift (relevant m)).1 = 1 := by
    by_contra h
    obtain ⟨r, hr, ht⟩ := Nat.exists_prime_and_dvd h
    have hr' : r ∈ relevant m := (mem_relevant hm).mpr ⟨hr, ht.trans hd⟩
    exact hr.ne_one ((complement_coprime hr hn).eq_one_of_dvd (ht.trans (hc r hr')))
  rw [he, hu, pow_one]

end GI.FiniteAlgebra
