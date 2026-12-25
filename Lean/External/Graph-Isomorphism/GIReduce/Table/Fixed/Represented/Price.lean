module

public import GIReduce.Table.Fixed.Represented.Run

@[expose] public section

/-!
# Absorbing the two exponential label parameters

The cluster count is at most the binary logarithm of the number of
rows, rounded up. The local group order is polynomial in P and the
number of rows. Thus both powers of two in the label bound are bounded
by a fixed power of the primitive monomial. This estimate permits the
larger row count used in the fixed-series traversal as well.
-/

namespace GI.Tables.Label.Representation

open GI.Faithful GI.Bound GI.Tables.Fixed GI.Tables.PrimitiveCost

variable {G H : Type} [Group G] [Group H] {s d k c : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (τ : RightAction H (Fin k)) (i : Fin k) (z : Representation τ.toPerm.range)
    (h : z.Bounded k d c)

theorem logarithm {W a : ℕ} (hw : 2 ≤ W) (ha : a ≤ W ^ 4) : 2 ^ Nat.clog 2 a ≤ W ^ 5 := by
  have hh : 1 < W ^ 4 := hw.trans (Nat.le_self_pow (by decide) _)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.clog_mono_right 2 ha)).trans
    ((Binary.pow_clog_le hh).trans (Size.mul (Size.one hw) le_rfl))

variable (hk : k ≤ t.measure R ^ 4)

include hk in
theorem local_cap : (Scales.mk d).P ^ c * k ^ c ≤ B R t r c ^ 4 := by
  have hn := t.min_measure R
  apply le_trans _ (Nat.pow_le_pow_left (cap R t r c) 4)
  rw [limit,imageCap,Monomial.eval,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  dsimp only
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (Scales.mk d).P_pos (by omega))
  apply le_trans (Nat.pow_le_pow_left hk c)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

include hk h in
theorem allowance_bound : allowance z.m (width k d c) ≤ B R t r c ^ 30 := by
  have hw := two R t r c
  have hn := hk.trans (Nat.pow_le_pow_left (packet R t r c) 4)
  have hm := (Nat.pow_le_pow_right (by decide : 0 < 2) h.clusters).trans (logarithm hw hn)
  have hu := logarithm hw (local_cap (c := c) r t hk)
  rw [allowance,Nat.pow_add,Nat.mul_comm 3 z.m,Nat.mul_comm 3 (width k d c),
    Nat.pow_mul,Nat.pow_mul 2 (width k d c)]
  have h₁ := Nat.pow_le_pow_left hm 3
  have h₂ := Nat.pow_le_pow_left hu 3
  rw [← Nat.pow_mul (B R t r c) 5 3] at h₁ h₂
  exact Size.mul h₁ h₂

variable (hg : S.gens.length ≤ t.measure R ^ 3)

include hk h hg in
theorem basis_bound : Orbit.basis S r t z.n k ≤ B R t r c ^ 5 := by
  let W := B R t r c
  have hw : 16 ≤ W := lower R t r c
  have hp := packet R t r c
  have hh : W ≤ W ^ 4 := Nat.le_self_pow (by decide) _
  have h₁ : 16 ≤ W ^ 4 := hw.trans hh
  have h₂ : t.measure R ≤ W ^ 4 := hp.trans hh
  have h₃ : t.measure R ^ r.operation ≤ W ^ 4 := (op R t r c).trans hh
  have hs : s ≤ W := (show s ≤ t.measure R by have := t.header R; omega).trans hp
  have h₄ : s ^ 2 ≤ W ^ 4 := Size.up (by omega) (Nat.pow_le_pow_left hs 2) (by decide)
  have h₅ : k ≤ W ^ 4 := hk.trans (Nat.pow_le_pow_left hp _)
  have h₆ := h.degree.trans h₅
  have h₇ : S.gens.length ≤ W ^ 4 :=
    Size.up (by omega) (hg.trans (Nat.pow_le_pow_left hp 3)) (by decide)
  apply le_trans _ (Size.mul (Size.one (by omega : 10 ≤ W)) (le_refl (W ^ 4)))
  unfold Orbit.basis
  omega

include hk h hg in
theorem solve_within (a : Cells H k) (f : Replies R r t) (hc : SmallCells s a) :
    Query.Within (fun q => q.val.measure R) f (z.solve S r t hd τ i h a)
      ⟨(B R t r c ^ 35) ^ 43,(B R t r c ^ 35) ^ 41,(B R t r c ^ 35) ^ 26⟩ := by
  have hw := Size.mul (z.basis_bound S r t τ h hk hg) (z.allowance_bound r t τ h hk)
  have he := Orbit.transitive_within S r t hd τ i z.positive
    (z.policy h τ.toPerm.rangeRestrict) (z.kernel_le τ) hw a f hc
  exact he

end GI.Tables.Label.Representation
