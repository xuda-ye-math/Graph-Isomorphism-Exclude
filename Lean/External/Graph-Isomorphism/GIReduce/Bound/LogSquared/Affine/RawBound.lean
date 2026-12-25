module

public import GIReduce.Bound.LogSquared.Affine.RawPrice

@[expose] public section

/-!
# Polynomial local prices before orbit tests

An arbitrary common upper bound for d and the ambient input size
can be used. No sensitivity to the number of leaves is hidden here.
-/

set_option autoImplicit false
namespace GI.LogSquared.Affine.Raw
open GI.Tables
variable {d n s N : ℕ}

theorem unit_bound (hn : 16 ≤ N) (hd : d ≤ N) (hs : s ≤ N) :
    unitCost d s ≤ N^41 := by
  have h2 := (by decide : 2 ≤ 16).trans hn
  have h₅₀ := (by decide : 50 ≤ 16^2).trans (Nat.pow_le_pow_left hn 2)
  have h₃ := Size.one ((by decide : 3 ≤ 16).trans hn)
  exact Size.add h2 (Nat.pow_le_pow_left (max_le hs hd) 40)
    (Size.up h2 (Size.mul h₅₀ (Size.plus h2 (Nat.pow_le_pow_left hs 12) h₃)) (by decide))

theorem single_bound (hn : 16 ≤ N) (hd : d ≤ N) :
    singleCost d N ≤ N^49 := by
  have h2 := (by decide : 2 ≤ 16).trans hn
  have h₆ : 1 ≤ N^6 := Nat.one_le_pow _ _ (by omega)
  rw [singleCost,funds,max_eq_right h₆]
  exact Size.plus h2 (Size.one (by omega))
    (Size.mul (Size.mul (Size.one h2) (le_refl (N^6))) (unit_bound hn hd le_rfl))

set_option exponentiation.threshold 1024 in
theorem price_bound (hn : 16 ≤ N) (hd : d ≤ N) (hs : n ≤ N) :
    price d n ≤ N^640 := by
  have h2 := (by decide : 2 ≤ 16).trans hn
  have ht := Nat.le_self_pow (by decide : 13 ≠ 0) N
  have hu := single_bound (hn.trans ht) (hd.trans ht)
  rw [← pow_mul] at hu
  exact (mono hs).trans (Size.plus h2 (le_refl (N^4)) (Size.mul (le_refl (N^2)) hu))

end GI.LogSquared.Affine.Raw
