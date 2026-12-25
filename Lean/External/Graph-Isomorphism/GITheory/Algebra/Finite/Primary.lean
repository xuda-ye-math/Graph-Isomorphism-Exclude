module

public import GITheory.Algebra.Finite.Fields

@[expose] public section

/-!
# Prime-power subgroups of finite cyclic groups

An element of prime-power order has a root of the next order exactly
while that order still divides the group size. For a surjective
homomorphism, a generator of the source primary subgroup maps to a
generator of the target primary subgroup. Neither assertion needs a
factorization at other primes in the algorithm.
-/

namespace GI.FiniteAlgebra

variable {G H : Type*} [Group G] [Finite G] [IsCyclic G]

theorem power_of_order_dvd {g x : G} (h : orderOf x ∣ orderOf g) :
    ∃ n < orderOf g, g ^ n = x := by
  classical
  let := Fintype.ofFinite G
  let s := (Finset.range (orderOf g)).image (fun n => g ^ n)
  let t := Finset.univ.filter (fun y : G => y ^ orderOf g = 1)
  have he : s = t := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [pow_right_comm, pow_orderOf_eq_one, one_pow]⟩
    · have hi : Set.InjOn (fun n => g ^ n) ↑(Finset.range (orderOf g)) := by
        simpa [Set.Iio, Set.InjOn] using (pow_injOn_Iio_orderOf (x := g))
      dsimp only [s]
      rw [Finset.card_image_of_injOn hi, Finset.card_range]
      exact IsCyclic.card_pow_eq_one_le (orderOf_pos g)
  have hx : x ∈ s := he ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, orderOf_dvd_iff_pow_eq_one.mp h⟩
  obtain ⟨n, hn, hn'⟩ := Finset.mem_image.mp hx
  exact ⟨n, Finset.mem_range.mp hn, hn'⟩

theorem root_of_order_dvd {r : ℕ} (hr : 0 < r) {x : G} (hd : orderOf x * r ∣ Nat.card G) :
    ∃ y : G, y ^ r = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  let n := Nat.card G / (orderOf x * r)
  have hn : n ≠ 0 := (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd)
    (Nat.mul_pos (orderOf_pos x) hr)).ne'
  have ho : orderOf (g ^ n) = orderOf x * r := by
    rw [orderOf_pow_of_dvd hn (hg ▸ Nat.div_dvd_of_dvd hd), hg]
    exact Nat.div_div_self hd Nat.card_pos.ne'
  have h' : orderOf ((g ^ n) ^ r) = orderOf x := by
    rw [orderOf_pow_of_dvd hr.ne' (by rw [ho]; exact dvd_mul_left _ _),
      ho, Nat.mul_div_cancel _ hr]
  obtain ⟨a, _, ha⟩ := power_of_order_dvd h'.symm.dvd
  exact ⟨(g ^ n) ^ a, (pow_right_comm _ _ _).trans ha⟩

omit [Finite G] [IsCyclic G] in
theorem order_root {r : ℕ} (hr : 0 < r) {x y : G} (hx : r ∣ orderOf x)
    (hy : y ^ r = x) : orderOf y = orderOf x * r := by
  subst x
  have h := hx.trans (orderOf_pow_dvd r)
  rw [orderOf_pow_of_dvd hr.ne' h, Nat.div_mul_cancel h]

omit [IsCyclic G] in
theorem no_root_primary {r : ℕ} (hr : r.Prime) {x : G}
    (hd : r ∣ Nat.card G) (hx : orderOf x = r ^ (Nat.card G).factorization r) :
    ∀ y : G, y ^ r ≠ x := by
  intro y hy
  have hrx : r ∣ orderOf x := by
    rw [hx]
    exact dvd_pow_self _ (Nat.ne_of_gt ((hr.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hd))
  have h := orderOf_dvd_natCard y
  rw [order_root hr.pos hrx hy, hx, ← pow_succ] at h
  exact Nat.pow_succ_factorization_not_dvd Nat.card_pos.ne' hr h


variable [Group H] [Finite H]

theorem primary_image_order (f : G →* H) (hf : Function.Surjective f) {r : ℕ}
    (hr : r.Prime) {x : G} (hx : orderOf x = r ^ (Nat.card G).factorization r) :
    orderOf (f x) = r ^ (Nat.card H).factorization r := by
  refine Nat.dvd_antisymm ?_ ?_
  · obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hr).mp ((orderOf_map_dvd f x).trans hx.dvd)
    have hd := orderOf_dvd_natCard (f x)
    rw [hj] at hd ⊢
    exact Nat.pow_dvd_pow _ ((hr.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hd)
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hg' : orderOf (f g) = Nat.card H := by
    apply orderOf_eq_card_of_forall_mem_zpowers
    intro y
    obtain ⟨v, rfl⟩ := hf y
    obtain ⟨n, _, rfl⟩ := power_of_order_dvd
      (show orderOf v ∣ orderOf g by rw [hg]; exact orderOf_dvd_natCard v)
    rw [map_pow]
    exact Subgroup.npow_mem_zpowers _ _
  let s := Nat.card G / r ^ (Nat.card G).factorization r
  have hs : orderOf (g ^ s) = orderOf x := by
    have ht := Nat.ordProj_dvd (Nat.card G) r
    have hn : s ≠ 0 := (Nat.div_pos (Nat.le_of_dvd Nat.card_pos ht)
      (pow_pos hr.pos _)).ne'
    rw [orderOf_pow_of_dvd hn (hg ▸ Nat.div_dvd_of_dvd ht), hg, hx]
    exact Nat.div_div_self ht Nat.card_pos.ne'
  obtain ⟨j, _, hj⟩ := power_of_order_dvd hs.dvd
  have hd : Nat.card H ∣ s * orderOf (f x) := by
    rw [← hg', orderOf_dvd_iff_pow_eq_one, pow_mul, ← map_pow, ← hj, map_pow,
      pow_right_comm, pow_orderOf_eq_one, one_pow]
  exact ((Nat.coprime_ordCompl hr (Nat.card_pos (α := G)).ne').pow_left _).dvd_of_dvd_mul_left
    ((Nat.ordProj_dvd _ _).trans hd)

end GI.FiniteAlgebra
