module

public import GIReduce.Table.Fixed.Split.Mass

@[expose] public section

/-!
# The number of normal-section tests

Following a single branch requires at most one test per binary logarithm
of the upper order. Refining the entire interval requires fewer than
twice the difference of the two binary logarithms. The argument applies
to any choice of an intermediate normal subgroup.
-/

namespace GI.Tables.Fixed.Splitter

variable {d k : ℕ} (D : Splitter d k) (x : ImageTask d k) {C : ℕ}
    (hf : ∀ (B U : Node x) h, B.Eligible U → (D.ask x B U h).2 ≤ C)

include hf in
theorem first_cost (U : Node x) (h : (Node.bot x).group < U.group) :
    (D.first x U h).2 ≤ U.rank * C := by
  induction U, h using first.induct D x with
  | case1 U h cost he hq =>
    have hc := hf _ _ h (U.first_eligible h)
    have hr := (Node.bot x).rank_mono U h
    rw [hq] at hc
    rw [first, hq]
    exact le_trans hc (Nat.le_mul_of_pos_left _ (by omega))
  | case2 U h cost M hl hu a z hy hq ih =>
    have hc := hf _ _ h (U.first_eligible h)
    rw [hq] at hc
    rw [hy] at ih
    rw [first, hq]
    simp only [hy]
    apply le_trans (Nat.add_le_add hc ih)
    rw [Nat.add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (M.rank_mono U hu)

variable {cap : ℕ} (hp : ∀ (B U : Node x) h, B.EligibleAt U cap → (D.ask x B U h).2 ≤ C)

include hp

theorem series_cost (B U : Node x) (h : B.group < U.group) (tail : Chain x.P x.b U.group)
    (hs : (D.series x B U h tail).1.sizes.prod ≤ cap) :
    (D.series x B U h tail).2 + C ≤ (U.rank - B.rank) * 2 * C := by
  induction B, U, h, tail using series.induct D x with
  | case1 B U h tail cost he hq =>
    have hc := hp _ _ h (D.series_eligible x B U h tail hs)
    rw [hq] at hc
    rw [series, hq]
    apply le_trans (Nat.add_le_add_right hc _)
    rw [← Nat.two_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt (B.rank_mono U h)))
  | case2 B U h tail cost M hl hu a z hy b w hw hq ih₁ ih₂ =>
    have hc := hp _ _ h (D.series_eligible x B U h tail hs)
    rw [hq] at hc
    have hg := (D.series_growth x B M hl a).1
    rw [series, hq] at hs
    simp only [hy, hw] at hs
    rw [hw] at hg
    rw [hy] at ih₁
    rw [hw] at ih₂
    specialize ih₁ (hg.trans hs)
    specialize ih₂ hs
    rw [series, hq]
    simp only [hy, hw]
    have h₁ := B.rank_mono M hl
    have h₂ := M.rank_mono U hu
    have he : U.rank - B.rank = (U.rank - M.rank) + (M.rank - B.rank) := by omega
    rw [he, Nat.add_mul, Nat.add_mul]
    exact le_trans (by dsimp only at hc; omega : cost + z + w + C ≤ z + C + (w + C))
      (Nat.add_le_add ih₁ ih₂)

theorem above_cost (F : First x) (hs : (D.above x F).1.sizes.prod ≤ cap) :
    (D.above x F).2 ≤ x.b ^ 2 * 2 * C := by
  dsimp only [above]
  by_cases h : (Node.ofFirst F).group < (Node.top x).group
  · erw [dite_eq_left h]
    apply le_trans (Nat.le_add_right _ C)
    dsimp only [above] at hs
    erw [dite_eq_left h] at hs
    apply le_trans (D.series_cost x hp _ _ h .top hs)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans (Nat.sub_le _ _)
      (Node.top x).rank_bound))
  · erw [dite_eq_right h]
    exact Nat.zero_le _

end GI.Tables.Fixed.Splitter
