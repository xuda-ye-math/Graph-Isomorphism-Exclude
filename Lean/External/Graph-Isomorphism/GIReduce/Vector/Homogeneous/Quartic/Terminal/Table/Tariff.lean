module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Block
public import GIReduce.Table.Quartic.Price

@[expose] public section

/-!
# A single true-degree reserve for the primitive computation

The numerical evaluation is independent of the class of the presentation.
Only the quotient's degree occurs in the scale, including when the
temporary generator list has been padded.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Tariff

open GI.Faithful GI.Bound GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {d N N' : ℕ}

private theorem le_scale (r : Rates) (a : ℕ) (hN : 16 ≤ N)
    (p : Monomial) (hp : p.param ≤ (PrimitiveCost.scale r a).param)
    (hs : p.size ≤ (PrimitiveCost.scale r a).size) :
    p.eval (Scales.mk d).P N ≤ (PrimitiveCost.scale r a).eval (Scales.mk d).P N := by
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Scales.mk d).P_pos hp)
    (Nat.pow_le_pow_right (by omega) hs)

private theorem work_le (r : Rates) (a : ℕ) (hN : 16 ≤ N) :
    r.localPrice.work.eval (Scales.mk d).P N ≤
      (PrimitiveCost.scale r a).eval (Scales.mk d).P N :=
  le_scale r a hN _ (by simp only [PrimitiveCost.scale]; omega)
    (by simp only [PrimitiveCost.scale]; omega)

def weight (r : Rates) := (priceScale r).param + (priceScale r).size + 1

def budget (r : Rates) (d N : ℕ) := amount d (weight r) N

variable (r : Rates) (hd : 5 ≤ d) (hN : 16 ≤ N) (hn : 16 ≤ N')
    (hc : N' ≤ (Power.polynomial 13).eval (Scales.mk d).P N)

include hd hN in
theorem bound :
    (Power.scale (innerRates r d) 13).eval (Scales.mk d).P N ≤ budget r d N := by
  have hw := work_le (d := d) (finalRates r d) 10 hN
  change (PrimitiveCost.power (Power.scale (innerRates r d) 13) 63).eval (Scales.mk d).P N ≤ _ at hw
  rw [PrimitiveCost.power_eval] at hw
  refine (Nat.le_self_pow (by decide : 63 ≠ 0) _).trans
    (hw.trans ((scale_bound r hd N).trans ?_))
  rw [budget,amount,Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (GI.Quartic.request_pos d)
    (show (priceScale r).param ≤ weight r by unfold weight; omega))
    (Nat.pow_le_pow_right (by omega) (by unfold weight; omega))

include hd hN hc in
theorem inner : (PrimitiveCost.scale (innerRates r d) 0).eval (Scales.mk d).P N' ≤
    budget r d N := by
  have h := bound r hd hN
  rw [Power.scale,Monomial.substitute_eval] at h
  exact ((PrimitiveCost.scale (innerRates r d) 0).mono_size _ hc).trans h

include hd hN hn hc in
theorem covers :
    let u := baseRates r d
    let a := exponent d
    (Prefix.majorant u a).eval (Scales.mk d).P N' ≤ budget r d N ∧
    u.localPrice.work.eval (Scales.mk d).P N' ≤ budget r d N ∧
    N' ≤ budget r d N ∧ N' ^ u.operation ≤ budget r d N := by
  let u := baseRates r d
  let a := exponent d
  have hw := (work_le (innerRates r d) 0 hn).trans (inner r hd hN hc)
  have he := (Monomial.plus_eval u.localPrice.work (Prefix.fee u a)
    (Scales.mk d).P_pos (show 2 ≤ N' by omega)).trans hw
  rw [Prefix.fee,PrimitiveCost.power_eval] at he
  have small (i : ℕ) (hi : i ≤ (PrimitiveCost.scale (innerRates r d) 0).size) :
      N' ^ i ≤ budget r d N := by
    have h := le_scale (d := d) (innerRates r d) 0 hn ⟨0,i⟩ (Nat.zero_le _) hi
    simp only [Monomial.eval,Nat.pow_zero,Nat.one_mul] at h
    exact h.trans (inner r hd hN hc)
  exact ⟨(Nat.le_self_pow (by decide : 20 ≠ 0) _).trans ((Nat.le_add_left _ _).trans he),
    (Nat.le_add_right _ _).trans he,
    (Nat.le_self_pow (by decide : 1 ≠ 0) _).trans (small 1 (by simp only [PrimitiveCost.scale]; omega)),
    small u.operation (by
      change (innerRates r d).operation ≤ _
      simp only [PrimitiveCost.scale]
      omega)⟩

end GI.Vector.Homogeneous.Terminal.Row.Tariff
