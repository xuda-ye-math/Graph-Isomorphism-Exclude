module

public import GITheory.Group.Geck.Translate

@[expose] public section

/-!
# The scalar calculation on a string of length at most three

The upper operator acts by binomial coefficients. Applying the lower
operator amounts to reversing the positions before and after this
calculation. All identities are polynomial after clearing powers of a
single unit.
-/

namespace GI.Geck.Bruhat

variable {E : Type*} [Field E]

/-- Read the coordinate in position `p` after an upper displacement. -/
def binomialStep (a : E) (p : ℕ) (f : ℕ → E) : E :=
  f p + a * (p * f (p-1)) + a^2 * (p.choose 2 * f (p-2)) + a^3 * (p.choose 3 * f (p-3))

theorem binomialStep_congr (a : E) (p : ℕ) {f g : ℕ → E} (h : ∀ t ≤ p, f t = g t) :
    binomialStep a p f = binomialStep a p g := by
  rw [binomialStep,binomialStep,h _ le_rfl,h _ (Nat.sub_le _ 1),h _ (Nat.sub_le _ 2),
    h _ (Nat.sub_le _ 3)]

set_option maxHeartbeats 600000 in
theorem binomialStep_weyl (c : Eˣ) (f : ℕ → E) {p n : ℕ} (hp : p ≤ n) (hn : n ≤ 3) :
    binomialStep c.val p (fun j => binomialStep (-c.val⁻¹) (n-j)
      (fun t => binomialStep c.val (n-t) f)) =
      c.val ^ ((p : ℤ) - (↑(n-p) : ℤ)) * ((-1:E) ^ (n-p) * f (n-p)) := by
  interval_cases n <;> interval_cases p <;>
    norm_num [binomialStep,Nat.choose,zpow_neg] <;> field_simp <;> ring

end GI.Geck.Bruhat
