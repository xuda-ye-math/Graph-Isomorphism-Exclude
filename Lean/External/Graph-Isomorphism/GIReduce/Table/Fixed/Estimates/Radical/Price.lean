module

public import GIReduce.Table.Fixed.Estimates.Radical.Units

@[expose] public section

/-!
# A polynomial work charge for radical and coordinate search

Each iteration pays for one atom search, closure and derived subgroup
tests, and a kernel computation on the combined domain. There is at
most one locator call per iteration. The per-operation allowance for
the kernel includes a whole coordinate computation, to permit a
conversion on every access to the auxiliary domain. These charges use
the same permutation and sift units as the normal splitter.
-/

namespace GI.Tables.Fixed.Radical.Cost

open GI.Simple GI.Bound GI.Tables.Fixed.Joint

variable {d k a : ℕ} (r : Rates) (hd : 5 ≤ d) (bound : ExceptionalOrder.{0} d a)

def locator (r : Rates) (a : ℕ) :=
  (OrderLocator.rates r a).localPrice.work.substitute ⟨0,2⟩

def units (b w : ℕ) := AtomSearch.units b + 8 * SplitWork.probe b + w ^ 12

def core (a : ℕ) :=
  ((Monomial.mk 0 32).plus ⟨0,13⟩).plus (PrimitiveCost.power (domain a) 12)

def round (r : Rates) (a : ℕ) :=
  (core a).product ((Monomial.mk 0 r.operation).plus (locator r a))

def total (r : Rates) (a : ℕ) :=
  (Monomial.mk 0 6).product ((locator r a).plus (round r a))

variable (x : ImageTask d k)

def reserve :=
  units x.b ((domain a).eval (Scales.mk d).P x.N) *
    (x.N ^ r.operation + (locator r a).eval (Scales.mk d).P x.N)

theorem core_le : units x.b ((domain a).eval (Scales.mk d).P x.N) ≤
    (core a).eval (Scales.mk d).P x.N := by
  have h₂ := le_trans (by decide : 2 ≤ 16) x.min_size
  have hp := (Scales.mk d).P_pos
  apply le_trans _ (Monomial.plus_eval _ _ hp h₂)
  rw [units,PrimitiveCost.power_eval]
  apply Nat.add_le_add_right
  apply le_trans _ (Monomial.plus_eval _ _ hp h₂)
  simpa only [Monomial.eval,pow_zero,one_mul] using
    Nat.add_le_add (AtomSearch.units_bound x.min_size x.rows)
      (Size.mul (Size.one (le_trans (by decide : 8 ≤ 16) x.min_size))
        (AtomSearch.probe_bound x.min_size x.rows))

theorem reserve_le : reserve (a := a) r x ≤ (round r a).eval (Scales.mk d).P x.N := by
  rw [round,Monomial.product_eval]
  apply Nat.mul_le_mul (core_le x)
  simpa only [Monomial.eval,pow_zero,one_mul] using
    Monomial.plus_eval ⟨0,r.operation⟩ (locator r a) (Scales.mk d).P_pos
      (le_trans (by decide : 2 ≤ 16) x.min_size)

theorem locator_le (s : State x a) (h : s.base.group < s.current.group) :
    (s.advance (OrderLocator.locate r hd bound) h).2 ≤
      (locator r a).eval (Scales.mk d).P x.N := by
  have hn := x.min_size
  have hs : x.b + 1 ≤ x.N ^ 2 :=
    Size.add (by omega) (Size.one x.rows) (Size.one (by omega : 1 ≤ x.N))
  rw [locator,Monomial.substitute_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  dsimp only [State.advance]
  split
  · exact OrderLocator.price r hd bound _
      (hn.trans (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _)) hs
  exact Nat.zero_le _

def run : Done x a × ℕ :=
  let w := compute (OrderLocator.locate r hd bound) x
  (w.1,w.2 + (x.b ^ 2 + 1) ^ 2 * reserve (a := a) r x)

theorem priced : (run r hd bound x).2 ≤ (total r a).eval (Scales.mk d).P x.N := by
  have h₂ := le_trans (by decide : 2 ≤ 16) x.min_size
  have h := (State.initial x a).finish_price (OrderLocator.locate r hd bound)
    (locator_le r hd bound x) _ (State.initial x a).length
  rw [total,Monomial.product_eval]
  apply le_trans (Nat.add_le_add h (Nat.mul_le_mul_left _ (reserve_le (a := a) r x)))
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul (by simpa [Monomial.eval] using rounds x)
    (Monomial.plus_eval _ _ (Scales.mk d).P_pos h₂)

end GI.Tables.Fixed.Radical.Cost
