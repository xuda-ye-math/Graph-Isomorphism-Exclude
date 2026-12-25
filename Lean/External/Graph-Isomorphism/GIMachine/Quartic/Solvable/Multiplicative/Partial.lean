module

public import GIMachine.Quartic.Solvable.Multiplicative.Generators

@[expose] public section

/-!
# The running gcd in the scalar lift

After a suffix of the prime list has been processed, the first
component of the merge is the product of the primary orders left in
the prefix. The second component is a power of the initial lift.
These identities give the precise inputs to each Euclidean step.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {G K : Type} [Group G]

section

variable [CommGroup K] [DecidableEq K]

private theorem unaffected (ps : List (G × K)) (N : ℕ) {r : ℕ} (hr : r.Prime)
    (l : List ℕ) (he : r ∉ l) (hp : ∀ q ∈ l, q.Prime) :
    ordCompl[r] ((l.map (primarySize N ps)).prod) = (l.map (primarySize N ps)).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have hq := hp q List.mem_cons_self
    obtain ⟨hne,hl⟩ := not_or.mp (mt List.mem_cons.mpr he)
    have h : ¬r ∣ primarySize N ps q := fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd))
    rw [List.map_cons,List.prod_cons,Nat.ordCompl_mul,
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hr).mpr (.inr h),
      ih hl (fun q hq => hp q (List.mem_cons_of_mem _ hq))]

theorem remaining (n : ℕ) (ps : List (G × K)) (lift : ℕ → G)
    (ht : imageOrder n ps ≠ 0) (before after : List ℕ) (he : before ++ after = smallPrimes n) :
    (merge (imageOrder n ps) (imageOrder n ps) 1 lift after).1 =
      (before.map (primarySize n.factorial ps)).prod := by
  induction after generalizing before with
  | nil =>
    rw [List.append_nil] at he
    rw [he]
    rfl
  | cons r rs ih =>
    let d := primarySize n.factorial ps
    have hp (q : ℕ) (hq : q ∈ before ++ r::rs) : q.Prime :=
      (mem_smallPrimes.mp (he ▸ hq)).1
    have hb (q : ℕ) (hq : q ∈ before) := hp q (List.mem_append_left _ hq)
    have ha (q : ℕ) (hq : q ∈ rs) :=
      hp q (List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have hr := hp r (List.mem_append_right _ List.mem_cons_self)
    have hd : (before ++ r::rs).Nodup := he.symm ▸ smallPrimes_nodup n
    obtain ⟨_,hs,hcross⟩ := List.nodup_append'.mp hd
    have hn : r ∉ before := fun h => hcross h List.mem_cons_self
    have hx := (List.nodup_cons.mp hs).1
    have hn' : imageOrder n ps = (before.map d).prod * (d r * (rs.map d).prod) := by
      rw [imageOrder,← he,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
    have hc : complementAt r (imageOrder n ps) = (before.map d).prod * (rs.map d).prod := by
      rw [complementAt,exponentAt_eq hr ht]
      have hd' : ordCompl[r] (d r) = 1 := Nat.ordCompl_self_pow (k :=
        height r n.factorial (bestPair n.factorial ps r).2) hr
      rw [hn',Nat.ordCompl_mul,unaffected _ _ hr before hn hb,
        Nat.ordCompl_mul,hd',one_mul,unaffected _ _ hr rs hx ha]
    have h : before ++ [r] ++ rs = smallPrimes n := by
      rwa [List.append_assoc,List.singleton_append]
    have cop := primarySize_coprime ps n.factorial r hr rs ha hx
    rw [merge]
    change Nat.gcd (merge _ _ _ _ rs).1 (complementAt r (imageOrder n ps)) = _
    rw [ih _ h,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      hc,Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]

end

section

variable [Group K] [DecidableEq K]

theorem partial_power (t : ℕ) (z : G × K) (y : K) (rs : List ℕ) :
    (merge t t 1 (liftAt t z y) rs).2 ∈ Subgroup.zpowers z.1 := by
  let C := Subgroup.zpowers z.1
  induction rs with
  | nil => exact C.one_mem
  | cons r rs ih =>
    exact C.mul_mem (C.zpow_mem ih _) (C.zpow_mem
      (C.pow_mem (C.pow_mem (Subgroup.mem_zpowers _) _) _) _)

theorem partial_commute (t : ℕ) (z : G × K) (y : K) (rs : List ℕ) (r : ℕ) :
    Commute (merge t t 1 (liftAt t z y) rs).2 (liftAt t z y r) := by
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (partial_power t z y rs)
  rw [← hi]
  exact (((Commute.refl z.1).zpow_left i).pow_right _).pow_right _

end
end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
