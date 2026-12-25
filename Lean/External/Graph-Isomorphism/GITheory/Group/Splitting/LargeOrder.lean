module

public import GITheory.Group.Primitive.Order
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

@[expose] public section

/-!
# Large alternating sections force an element of large order

Use one cycle of every length from two to m. Squaring ensures even
parity and costs at most a factor two in the order. The binomial row
bound for the least common multiple avoids prime distribution estimates.
-/

namespace GI.Splitting

open Equiv Primitive

theorem lcm_large (n : ℕ) : 2 * n^16 < Nat.lcmUpto (64 * height n) := by
  let a := 16 * height n
  have ha : 2 ≤ a := by have := height_pos n; unfold a; omega
  have hm : 64*height n = 4*a := by unfold a; omega
  have he : 4*a+1 ≤ 2^(2*a) := by
    calc
      _ ≤ (a+1)^2 := by nlinarith
      _ ≤ (2^a)^2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
      _ = _ := by rw [← pow_mul,mul_comm a]
  have h := Chebyshev.two_pow_le_mul_lcmUpto (4*a)
  have h' : 2^(2*a) ≤ Nat.lcmUpto (4*a) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(2*a) by positivity)
    rw [← pow_add, show 2*a+2*a = 4*a by omega]
    exact h.trans (Nat.mul_le_mul_right _ he)
  rw [hm]
  apply lt_of_lt_of_le _ h'
  have hn : n^16 ≤ 2^a := by
    rw [show a = height n * 16 by unfold a; omega, pow_mul]
    exact Nat.pow_le_pow_left (height_bound n).le _
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hn) (by
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega))

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem realize (m : ℕ) (hn : m^2 ≤ Fintype.card X) :
    ∃ g : Perm X, Nat.lcmUpto m ∣ orderOf g := by
  let L := Finset.Icc 2 m
  have he : L.val.sum ≤ Fintype.card X := by
    rw [Finset.sum_val]
    refine (Finset.sum_le_card_nsmul L id m (fun x h => (Finset.mem_Icc.mp h).2)).trans ?_
    rw [smul_eq_mul]
    have h : L.card ≤ m := by unfold L; rw [Nat.card_Icc]; omega
    exact (Nat.mul_le_mul_right _ h).trans (by rw [← pow_two]; exact hn)
  obtain ⟨g,hg⟩ := (Perm.exists_with_cycleType_iff X (m := L.val)).mpr
    ⟨he, fun _ h => (Finset.mem_Icc.mp (Finset.mem_mk.mpr h)).1⟩
  refine ⟨g, ?_⟩
  rw [← Perm.lcm_cycleType g, hg]
  apply Finset.lcm_dvd
  intro b hb
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hb
  by_cases h : b = 1
  · simp [h]
  exact Multiset.dvd_lcm (show b ∈ L from Finset.mem_Icc.mpr ⟨by omega,h2⟩)

theorem long_even {n : ℕ} (hx : (64 * height n)^2 ≤ Fintype.card X) :
    ∃ g ∈ alternatingGroup X, n^16 < orderOf g := by
  obtain ⟨a,ha⟩ := realize _ hx
  refine ⟨a^2,Perm.mem_alternatingGroup.mpr (by rw [map_pow, Int.units_sq]),?_⟩
  have he : orderOf a ∣ 2 * orderOf (a^2) :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul,pow_orderOf_eq_one])
  have hl := (lcm_large n).trans_le (Nat.le_of_dvd (orderOf_pos _) ha)
  have hu := Nat.le_of_dvd (Nat.mul_pos (by decide) (orderOf_pos _)) he
  omega

end GI.Splitting
