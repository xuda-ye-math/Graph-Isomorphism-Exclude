module

public import GITheory.Group.Primitive.Bounds
public import GITheory.Auxiliary.Normalization.Scale
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Repeated wide steps on a retained forest

A domain of size m holds four times m minus its binary length, with the
subtraction made before scaling. This integer potential is superadditive.
When an aligned class is replaced by its children the aggregate loss
pays for enumerating the whole top image, including the case in which
no individual child is wide. Subsequent refinements only lower the cost.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open GI.Primitive

def wide (m : ℕ) := m - height m

variable {m n a w : ℕ}

theorem height_le (hm : 0 < m) : height m ≤ m := by
  apply (Nat.log_lt_of_lt_pow hm.ne' Nat.lt_two_pow_self : Nat.log 2 m < m)

theorem height_mul (hm : 0 < m) (hn : 0 < n) :
    height (m*n) ≤ height m + height n := by
  apply Nat.log_lt_of_lt_pow (Nat.mul_pos hm hn).ne'
  rw [pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt (height_bound _).le (height_bound _) (Nat.two_pow_pos _)

theorem height_add (hm : 0 < m) (hn : 0 < n) :
    height (m+n) ≤ height m + height n := by
  apply Nat.log_lt_of_lt_pow (Nat.add_pos_left hm _).ne'
  have hx := height_bound m
  have hy := height_bound n
  have h1 : 2 ≤ 2 ^ height m := by omega
  have h2 : 2 ≤ 2 ^ height n := by omega
  rw [pow_add]
  nlinarith

theorem height_large (ha : 1024 ≤ a) : 4 * height a ≤ a := by
  have hc : 10 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by decide) ha
  have h (k : ℕ) (hk : 10 ≤ k) : 4 * (k+1) ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  exact (h _ hc).trans (Nat.pow_log_le_self _ (by omega))

@[simp] theorem wide_zero : wide 0 = 0 := by simp [wide]

theorem wide_add (m n : ℕ) : wide m + wide n ≤ wide (m+n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have := height_add hm hn
  have := height_le hm
  have := height_le hn
  unfold wide
  omega

theorem wide_mono (h : m ≤ n) : wide m ≤ wide n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_add_right _ _).trans (wide_add m k)

theorem wide_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, wide (f i)) ≤ wide (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (Nat.add_le_add_left ih _).trans (wide_add _ _)

theorem height_sum {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (hp : 0 < ∑ i ∈ s, f i) :
    height (∑ i ∈ s, f i) ≤ ∑ i ∈ s, height (f i) := by
  have h := wide_sum s f
  have e : (∑ i ∈ s, f i) ≤ (∑ i ∈ s, wide (f i)) + ∑ i ∈ s, height (f i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by unfold wide; omega
  have hw := height_le hp
  unfold wide at *
  omega

theorem wide_fiber (ha : 1024 ≤ a) (hw : 0 < w) :
    a * height w + 2 * (a * wide w) ≤ 2 * wide (a*w) := by
  have hh := height_mul (by omega : 0 < a) hw
  have hc := height_large ha
  have hl := height_le hw
  have hp := height_pos w
  have he : a * wide w + a * height w = a*w := by
    rw [← Nat.mul_add, wide, Nat.sub_add_cancel hl]
  have hm : a + 4 * height w ≤ 2 * (a * height w) := by
    have h1 := Nat.le_mul_of_pos_right a hp
    have h2 := Nat.mul_le_mul_right (height w) (show 4 ≤ a by omega)
    omega
  unfold wide at *
  omega

theorem wide_class {ι : Type*} (s : Finset ι) (width : ι → ℕ)
    (ha : 1024 ≤ a) (hw : ∀ i ∈ s, 0 < width i)
    (hb : a ≤ (∑ i ∈ s, width i) ^ 2) :
    a * height a + 4 * (∑ i ∈ s, a * wide (width i)) ≤
      4 * (∑ i ∈ s, wide (a * width i)) := by
  let b := ∑ i ∈ s, width i
  have hp : 0 < b := by
    by_contra! he
    change a ≤ b ^ 2 at hb
    rw [Nat.eq_zero_of_le_zero he] at hb
    omega
  have hu : height a ≤ 2 * (∑ i ∈ s, height (width i)) := by
    have hq : height a ≤ height (b*b) :=
      Nat.add_le_add_right (Nat.log_mono_right (by simpa [b, pow_two] using hb)) _
    have h := height_sum (s := s) (f := width) hp
    have := height_mul hp hp
    change height b ≤ _ at h
    omega
  have h := Finset.sum_le_sum (s := s) fun i hi => wide_fiber ha (hw i hi)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h
  rw [← Finset.mul_sum]
  have he := Nat.mul_le_mul_left a hu
  rw [Nat.mul_left_comm a 2] at he
  omega

theorem wide_index (a : ℕ) : a.factorial ≤ 2 ^ (a * height a) := by
  rw [Nat.mul_comm]
  exact Normalization.factorial_bound (height_bound _).le

end GI.Auxiliary.SingleExponential.Forest
