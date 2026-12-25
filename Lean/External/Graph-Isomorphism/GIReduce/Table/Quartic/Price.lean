module

public import GIReduce.Table.Quartic.Service

@[expose] public section

/-!
# Uniform request prices for the listed table service

Only the parameter exponent of the table scale depends on the chart
cutoff. Substitution, addition and fixed powers preserve a linear
bound in that cutoff. The exponent of the record length is unchanged.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Quartic GI.Bound GI.Tables.Fixed.Joint

variable {d N : ℕ}

def scale (r : Rates) (a : ℕ) :=
  let b := Prefix.preparedRates (splitRates r) 10 a
  PrimitiveCost.scale (Power.rates (Prefix.rates b a) 13) 10

private def LinearBound (a n m : ℕ) := n ≤ (a + 1) * m

namespace LinearBound

variable {a n m p q : ℕ}

private theorem const (a n : ℕ) : LinearBound a n n :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem add (h : LinearBound a n m) (i : LinearBound a p q) :
    LinearBound a (n + p) (m + q) := by
  unfold LinearBound
  rw [Nat.mul_add]
  exact Nat.add_le_add h i

private theorem max_le (h : LinearBound a n m) (i : LinearBound a p q) :
    LinearBound a (max n p) (max m q) := by
  unfold LinearBound at *
  exact _root_.max_le (h.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
    (i.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

private theorem mul (h : LinearBound a n m) (p : ℕ) :
    LinearBound a (n * p) (m * p) := by
  unfold LinearBound
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

private theorem sparse (a : ℕ) :
    LinearBound a (Simple.sparseExponent a 0) (Simple.sparseExponent 0 0) := by
  unfold LinearBound Simple.sparseExponent
  omega

end LinearBound

private theorem scale_param (r : Rates) (a : ℕ) :
    LinearBound a (scale r a).param (scale r 0).param := by
  simp only [scale,PrimitiveCost.scale,Power.rates,Power.scale,Power.polynomial,
    Prefix.rates,Prefix.fee,Prefix.majorant,Prefix.preparedRates,Radical.auxiliaryCap,
    Radical.areaCap,Radical.markPrice,Radical.Cost.total,Radical.Cost.round,Radical.Cost.core,
    Radical.Cost.domain,Radical.Cost.locator,OrderLocator.rates,OrderLocator.initial,
    Recognition.Work.extra,CoordinateCost.rates,
    CoordinateCost.cost,Section.Seed.extra,Section.Seed.cap,supplement,
    Monomial.product,Monomial.plus,Monomial.substitute,PrimitiveCost.power,Nat.zero_mul]
  with_reducible repeat' first
    | exact LinearBound.const _ _
    | exact LinearBound.sparse _
    | apply LinearBound.add
    | apply LinearBound.max_le
    | apply LinearBound.mul

private theorem scale_size (r : Rates) (a : ℕ) :
    (scale r a).size = (scale r 0).size := by
  simp only [scale,PrimitiveCost.scale,Power.rates,Power.scale,Power.polynomial,
    Prefix.rates,Prefix.fee,Prefix.majorant,Prefix.preparedRates,Radical.auxiliaryCap,
    Radical.areaCap,Radical.markPrice,Radical.Cost.total,Radical.Cost.round,Radical.Cost.core,
    Radical.Cost.domain,Radical.Cost.locator,OrderLocator.rates,OrderLocator.initial,
    Recognition.Work.extra,CoordinateCost.rates,
    CoordinateCost.cost,Section.Seed.extra,Section.Seed.cap,supplement,
    Monomial.product,Monomial.plus,Monomial.substitute,PrimitiveCost.power]

def priceScale (r : Rates) : Monomial := ⟨(9410 + 1) * (scale r 0).param,(scale r 0).size⟩

def prices (r : Rates) : Prices :=
  ⟨PrimitiveCost.power (priceScale r) 29,PrimitiveCost.power (priceScale r) 7,
    PrimitiveCost.power (priceScale r) 13⟩

private theorem lift_power {x y i j : ℕ} (h : x ^ i ≤ y ^ j) (c : ℕ) :
    x ^ (i * c) ≤ y ^ (j * c) := by
  rw [Nat.pow_mul,Nat.pow_mul]
  exact Nat.pow_le_pow_left h _

theorem scale_bound (r : Rates) (hd : 5 ≤ d) (N : ℕ) :
    (PrimitiveCost.scale (finalRates r d) 10).eval (Scales.mk d).P N ≤
      (priceScale r).eval (requestScale d) N := by
  change (scale r (exponent d)).eval _ _ ≤ _
  rw [Monomial.eval,priceScale,Monomial.eval]
  rw [scale_size r (exponent d)]
  apply Nat.mul_le_mul_right
  apply le_trans (Nat.pow_le_pow_right (Scales.mk d).P_pos (scale_param r (exponent d)))
  exact lift_power (cutoff_upper hd 1) (scale r 0).param

theorem prices_bound (r : Rates) (hd : 5 ≤ d) :
    let p := prices r
    let l := (tableRates r d).limits (Scales.mk d) N
    l.work ≤ p.work.eval (requestScale d) N ∧
      l.calls ≤ p.calls.eval (requestScale d) N ∧
      l.bits ≤ p.bits.eval (requestScale d) N := by
  simp only [tableRates,Rates.limits,PrimitiveCost.rates,PrimitiveCost.prices,
    prices,PrimitiveCost.power_eval]
  have h := scale_bound r hd N
  exact ⟨Nat.pow_le_pow_left h 29,Nat.pow_le_pow_left h 7,Nat.pow_le_pow_left h 13⟩

end GI.Tables.Fixed.Quartic
