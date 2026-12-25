module

public import GITheory.LogSquared.Polar.Budget

@[expose] public section

/-!
# The small and large radical cases share one absolute exponent
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
variable {q m n k l t B E : ℕ}

namespace Scale
variable (S : Scale q m n k l t) {r : ℕ} (hr : 40008 ≤ r)

include S hr

theorem large_budget : q^((m+1).choose 2) ≤ n^r * q^(4*k.choose 2) :=
  S.whole.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right S.pos
    ((by decide : total ≤ 40008).trans hr)))

theorem small_budget (h : q^(k.choose 2) ≤ n) :
    q^((m+1).choose 2) ≤ n^r := by
  apply S.whole.trans
  rw [Nat.mul_comm 4,pow_mul q]
  have hx : total+4 ≤ r := hr
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right S.pos hx)

omit hr in
theorem enough (hm : 9 ≤ m) (h : n < q^(k.choose 2)) : 4 ≤ k := by
  by_contra! hk
  exact h.not_ge ((Nat.pow_le_pow_right S.positive (small hm hk)).trans S.vectors)

end Scale
end GI.LogSquared.Polar
