module

public import GIReduce.Table.Fixed.Estimates.Radical.Bounds

@[expose] public section

/-!
# Per-row label and preparation prices

The enclosing table algorithm may enlarge its packet before calling
the quotient solver. These estimates are uniform for every enlargement
N with the row count bounded by N⁴. Charge twelve powers of the
combined input and label degrees, including a coordinate conversion
and a packet operation at every step.
-/

namespace GI.Tables.Fixed.Radical

open GI.Simple GI.Tables.Label GI.Bound

def markPrice (r : Rates) (a : ℕ) : Monomial :=
  (PrimitiveCost.power ⟨sparseExponent a 0,7⟩ 12).product
    ((Monomial.mk 0 r.operation).plus (Cost.locator r a))

variable {d k a n N : ℕ} {x : ImageTask d k}

namespace Done

variable (z : Done x a) (hd : 5 ≤ d) (τ : RightAction x.P (Fin n))
    (hb : z.base.group ≤ τ.toPerm.ker) (i : Fin n) (F : First x) (hf : IsMulCommutative F.U)
    (r : Rates) (hN : x.N ≤ N) (hn : n ≤ N ^ 4)

def price (r : Rates) (N : ℕ) :=
  (n + 1 + x.b + (d + 2) + (z.marking hd τ hb i).n) ^ 12 *
    (N ^ r.operation + (Cost.locator r a).eval (Scales.mk d).P N)

include hf hN

theorem points_le :
    (z.marking hd τ hb i).n ≤ (auxiliaryCap a).eval (Scales.mk d).P (Nat.clog 2 N + 1) :=
  (z.degree hd τ hb i F hf).trans (points (x.min_size.trans hN) (x.rows.trans hN))

theorem clusters_le : (z.marking hd τ hb i).m ≤ 26 * Nat.clog 2 N + 1 :=
  (z.clusters hd τ hb i F hf).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (x.rows.trans hN))) _)

include hn

theorem area_le :
    allowance (z.marking hd τ hb i).m (localWidth n (narrow d a)) ≤
      (areaCap a).eval (Scales.mk d).P N := by
  exact area (x.min_size.trans hN) hn (z.clusters_le hd τ hb i F hf hN) narrow_le

theorem fourth_le :
    allowance (z.marking hd τ hb i).m (localWidth n (fourth d a)) ≤
      (fourthCap a).eval (2 ^ ((Scales.mk d).r ^ 4)) N := by
  exact area (x.min_size.trans hN) hn (z.clusters_le hd τ hb i F hf hN) (pow_mul _ _ _).le

theorem price_le : z.price hd τ hb i r N ≤ (markPrice r a).eval (Scales.mk d).P N := by
  have hm := x.min_size.trans hN
  have hp := (Scales.mk d).P_pos
  have hv := z.points_le hd τ hb i F hf hN
  have hl : Nat.clog 2 N + 1 ≤ N := by
    have h : N ≤ 2 ^ (N-1) := le_trans (by omega) (Binary.succ_le_pow _)
    have := Nat.clog_le_of_le_pow h
    omega
  have hf' := hv.trans ((auxiliaryCap a).mono_size (Scales.mk d).P hl)
  let q := (Scales.mk d).P ^ sparseExponent a 0
  have hp' : 0 < q := Nat.pow_pos hp
  have hd' : d + 2 ≤ q * N^6 :=
    (Scales.mk d).degree_le_P.trans ((Nat.le_self_pow (by unfold sparseExponent; omega) _).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))
  have hu : N^4 ≤ q * N^6 :=
    (Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 4 ≤ 6)).trans
      (Nat.le_mul_of_pos_left _ hp')
  have hb' := x.rows.trans hN
  have hw : N ≤ N ^ 4 := Nat.le_self_pow (by decide) _
  change (z.marking hd τ hb i).n ≤ q * N^6 at hf'
  have ht : n + 1 + x.b + (d + 2) + (z.marking hd τ hb i).n ≤ q * N^7 := by
    rw [pow_succ N 6,← mul_assoc]
    exact le_trans (by omega) (Nat.mul_le_mul_left _ (show 5 ≤ N by omega))
  rw [markPrice,Monomial.product_eval,PrimitiveCost.power_eval]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left ht 12)
  simpa only [Monomial.eval,pow_zero,one_mul] using
    Monomial.plus_eval ⟨0,r.operation⟩ (Cost.locator r a) hp (show 2 ≤ N by omega)

end Done

end GI.Tables.Fixed.Radical
