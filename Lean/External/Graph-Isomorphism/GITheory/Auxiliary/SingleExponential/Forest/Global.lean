module

public import GITheory.Auxiliary.SingleExponential.Forest.Packing

@[expose] public section

/-!
# Two global charges on changing top domains

The cost of killing a wide aligned class is paid by the binary length
deficit of the old domains. Splitting a large support into balanced
parts is paid by the floor of a single normalized sum of squares.
Neither payment loses a rounding unit on a later restriction.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open GI.Primitive

variable {X : Type*} [DecidableEq X] {A U V : Finset (Finset X)} {a n : ℕ}

theorem Fits.wide_drop (h : Fits V U) (hs : Separate U) (hv : Separate V)
    (hA : A ⊆ U) (ha : 1024 ≤ a) (w : Finset X → ℕ)
    (hw : ∀ u ∈ A, 0 < w u) (he : ∀ u ∈ A, u.card = a * w u)
    (hb : a ≤ (∑ u ∈ A, w u)^2)
    (hl : ∀ u ∈ A, (∑ v ∈ inside V u, wide v.card) ≤ a * wide (w u)) :
    a * height a + 4 * (∑ v ∈ V, wide v.card) ≤ 4 * (∑ u ∈ U, wide u.card) := by
  have hx := selected hA (fun u => wide u.card) (fun u => ∑ v ∈ inside V u, wide v.card)
    (fun u => wide u.card) (fun u => a * wide (w u)) (fun u _ => hv.inside_wide u)
    (fun u hu => by have := hl u hu; omega)
  rw [← h.sum hs hv (fun u => wide u.card)] at hx
  have hy := wide_class A w ha hw hb
  rw [← Finset.sum_congr (s₁ := A) (s₂ := A) rfl
    (show ∀ u ∈ A, wide u.card = wide (a * w u) from fun u hu => congrArg wide (he u hu))] at hy
  omega

theorem Separate.balanced (h : Separate V) (u : Finset X)
    (hs : ∀ v ∈ inside V u, 3 * v.card ≤ 2 * u.card) :
    3 * (∑ v ∈ inside V u, v.card^2) ≤ 2 * u.card^2 := by
  calc
    _ ≤ ∑ v ∈ inside V u, 2 * u.card * v.card := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v hv => by
        rw [pow_two,← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (hs v hv)
    _ ≤ _ := by
      rw [← Finset.mul_sum,pow_two,← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (h.inside_le _)

theorem Fits.support_drop (h : Fits V U) (hs : Separate U) (hv : Separate V)
    (hA : A ⊆ U) (hn : 0 < n) (ha : ∀ u ∈ A, a ≤ u.card)
    (hb : n ≤ 12 * ∑ u ∈ A, u.card)
    (hl : ∀ u ∈ A, ∀ v ∈ inside V u, 3 * v.card ≤ 2 * u.card) :
    a + 36 * (∑ v ∈ V, v.card^2) / n ≤ 36 * (∑ u ∈ U, u.card^2) / n := by
  have hx := selected hA (fun u => 3*u.card^2) (fun u => 3*∑ v ∈ inside V u, v.card^2)
    (fun u => u.card^2) (fun _ => 0)
    (fun u _ => Nat.mul_le_mul_left _ (hv.inside_square u))
    (fun u hu => by have := hv.balanced u (hl u hu); omega)
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const_zero,Nat.add_zero,
    ← h.sum hs hv (fun u => u.card^2)] at hx
  have hy : a * n ≤ 12 * ∑ u ∈ A, u.card^2 := by
    refine (Nat.mul_le_mul_left a hb).trans ?_
    rw [Nat.mul_left_comm,Finset.mul_sum]
    apply Nat.mul_le_mul_left
    exact Finset.sum_le_sum fun u hu => by rw [pow_two]; exact Nat.mul_le_mul_right _ (ha u hu)
  apply (Nat.le_div_iff_mul_le hn).mpr
  rw [Nat.add_mul]
  have := Nat.div_mul_le_self (36 * ∑ v ∈ V, v.card^2) n
  omega

end GI.Auxiliary.SingleExponential.Forest
