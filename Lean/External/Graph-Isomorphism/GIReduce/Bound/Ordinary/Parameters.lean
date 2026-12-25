module

public import GIReduce.Bound.Ordinary.Units

@[expose] public section

/-!
# Uniform exponents for both invocations

The first invocation pays for building the split cover, one ordinary
dialogue and the conversion of each short request to an internal one.
The second invocation sends the short requests unchanged. The later
window and projection adapters specialize their own price fields.
-/

namespace GI.Faithful.Ordinary

open GI.Bound

namespace Rules

def anchor : Monomial := ⟨0,5⟩

def logFactor : Monomial := ⟨anchor.param + anchor.size + 1,1⟩

def conversion (e : ℕ) : Prices := ⟨⟨0,16+e⟩,⟨0,0⟩,⟨0,15⟩⟩

def initialization (e : ℕ) : Monomial := ⟨0,65+e⟩

variable (c : Rules) (e : ℕ)

def expanded := c.prices.thenRun (conversion e)

def initial : Prices where
  work := (initialization e).plus ((c.expanded e).work.substitute anchor)
  calls := (c.expanded e).calls.substitute anchor
  bits := (c.expanded e).bits.substitute anchor

def initialOrder := (cutMonomial.plus ⟨0,1⟩).product (c.order.substitute logFactor)

def parameters : Parameters where
  first := c.initial e
  second := c.prices
  order := c.initialOrder
  base := c.base
  index := c.index
  layers := ⟨0,e⟩
  mapPower := e
  direct := e

theorem square_sum {a b n y z : ℕ} (ha : a^2 ≤ n*y^2) (hb : b^2 ≤ n*z^2) :
    (a+b)^2 ≤ n*(y+z)^2 := by
  have hc : a*b ≤ n*y*z := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact (Nat.mul_le_mul ha hb).trans_eq (by ring)
  nlinarith

end Rules

variable {d e : ℕ} {x : Input d} (t : Terminal x cutMonomial)

theorem anchor_le (P : ℕ) : t.promote.measure ≤ Rules.anchor.eval P (x.degree+2) := by
  rw [Rules.anchor,Monomial.eval,Nat.pow_zero,Nat.one_mul]
  exact t.promote.compressed_size t.promote.compact

theorem log_anchor : Nat.clog 2 t.promote.measure + 1 ≤
    Rules.logFactor.eval (Scales.mk d).P (logSize x.degree + 1) := by
  rw [Rules.logFactor,Monomial.eval,pow_one]
  exact Rules.anchor.log_substitute _ (anchor_le t _)

theorem scale_bound (hs : 1 ≤ x.degree) : t.frame.scale^2 ≤
    x.degree * ((cutMonomial.plus ⟨0,1⟩).eval (Scales.mk d).P (logSize x.degree + 1))^2 := by
  have hl : 2 ≤ logSize x.degree+1 := Nat.succ_le_succ (Nat.clog_pos (by decide) (by omega))
  have h := Monomial.plus_eval cutMonomial ⟨0,1⟩ (Scales.mk d).P_pos hl
  rw [show (Monomial.mk 0 1).eval (Scales.mk d).P (logSize x.degree+1) =
      logSize x.degree+1 from by simp [Monomial.eval]] at h
  have hu : t.frame.scale ≤ t.frame.topLog + 1 + (t.frame.maxLog + 1) := by
    unfold Frame.scale
    omega
  exact (Nat.pow_le_pow_left hu 2).trans
    ((Rules.square_sum t.frame_top (t.frame_max hs)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)))

variable {c : Rules} {r : Short d} (h : t.frame.Allowed c r)

include h in
theorem first_order (hs : 1 ≤ x.degree) : (r.internal.logOrder + 1)^2 ≤
    x.degree * (c.initialOrder.eval (Scales.mk d).P (logSize x.degree+1))^2 := by
  rw [Rules.initialOrder, Monomial.product_eval,Monomial.substitute_eval]
  apply (Nat.pow_le_pow_left h.combined 2).trans
  rw [mul_pow,mul_pow,← Nat.mul_assoc]
  exact Nat.mul_le_mul (scale_bound t hs)
    (Nat.pow_le_pow_left (c.order.mono_size _ (log_anchor t)) 2)

include h in
theorem first_size (e : ℕ) :
    r.internal.measure ≤ (c.initial e).bits.eval (Scales.mk d).P (x.degree+2) := by
  change _ ≤ ((c.expanded e).bits.substitute Rules.anchor).eval _ _
  rw [Monomial.substitute_eval,Rules.expanded,← Prices.bits_substitute]
  simp only [Rules.conversion,Monomial.eval,Nat.pow_zero,Nat.one_mul]
  exact r.internal_length.trans (Nat.pow_le_pow_left
    (h.bits.trans (c.prices.bits.mono_size _ (anchor_le t _))) _)

def asFirst (e : ℕ) (hs : 1 ≤ x.degree) (z : t.frame.Request c) : (c.parameters e).First x :=
  ⟨z.val.internal,z.val.internal.logOrder,rfl,first_size t z.property e,
    first_order t z.property hs⟩

def asSecond (e : ℕ) (j : Internal d) (z : (whole j).Request c) :
    (c.parameters e).Request j :=
  ⟨z.val,z.property.index (whole_top j),by
    have h := z.property.degree
    rw [whole_max] at h
    exact h⟩

end GI.Faithful.Ordinary
