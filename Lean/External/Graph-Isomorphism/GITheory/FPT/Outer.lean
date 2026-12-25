module

public import GITheory.FPT.Factors
public import GITheory.FPT.Scale
public import GITheory.Group.Height.Outer.Order.Classified
public import GITheory.Group.Height.Outer.Order.Vector.Classified

@[expose] public section

/-!
# Outer order and vector alphabet under the named classification

A faithful action has degree at least two. This converts the absolute sporadic
bound into a power of that degree. For the vector alphabet one can instead
raise the internal degree once and keep the original exponent exactly.
-/

namespace GI.CFSG

open Simple

private theorem vector_order_of_root {T : Type} [Group T] [Finite T] [IsSimpleGroup T]
    {b d : ℕ} (hr : BoundedRoot.{0,0} T b) (hd : EmbedsSym d T)
    (hb : 2*b*(2+2*b) ≤ 17408*Scales.vectorPadBits) :
    Nat.card (MulAut T) ≤ d ^ (17408 * Scales.vectorPadBits) := by
  apply hr.aut_power.trans
  apply (Nat.pow_le_pow_left (hr.order hd) _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hd.two_le) hb

private theorem exceptional_vector_order {T : Type} [Group T] [Finite T] [IsSimpleGroup T]
    {d : ℕ} (h : ExceptionalFactor T) (hd : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ d ^ (17408 * Scales.vectorPadBits) := by
  rcases h with hm | ⟨hr, -⟩
  · exact hm.vector_order hd
  exact vector_order_of_root hr hd (by decide)

theorem Factors.outer_order (main : Factors) : OuterOrder.{0} Scale.outerPower := by
  intro T _ _ _ _ n hn
  have lift {a : ℕ} (ha : Nat.card (Outer T) ≤ n ^ a) (hle : a ≤ 2^34) :
      Nat.card (Outer T) ≤ n ^ Scale.outerPower :=
    ha.trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hn.two_le)
      (hle.trans (le_max_left _ _)))
  rcases main T with (ha | hc | he) | hs
  · exact lift (a := 1) (by rw [ha.outer_card, pow_one]; exact hn.two_le) (by decide)
  · exact lift (hc.outer hn) (by decide)
  · exact lift (he.bounded.outer hn) (by decide)
  exact (outer_card_le_aut T).trans <| hs.aut_order.trans <|
    (Nat.pow_le_pow_left hn.two_le _).trans <|
      Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hn.two_le) (le_max_right _ _)

variable {s : Scales}

private theorem raise_power {a m n : ℕ} (h : a ≤ s.P ^ m) (hm : m ≤ n) :
    a ≤ s.P ^ n :=
  h.trans (Nat.pow_le_pow_right s.P_pos hm)

private theorem power_clog {a n : ℕ} (h : a ≤ s.P ^ n) :
    Nat.clog 2 a ≤ n * s.r ^ 2 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm, Nat.pow_mul]
  exact h

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

omit [Group.IsPerfect T] in
private theorem vector_models (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T)
    (hb : Scales.vectorPadBits ≤ s.r)
    (ht : NaturalAlternating T ∨ ClassicalFamily T ∨ ExceptionalFactor T) :
    Nat.card (MulAut T) ≤ s.P ^ 17408 := by
  rcases ht with h | hc | he
  · exact (ha h).elim
  · exact hc.vector_aut hd
  have hd' : s.d ≤ 2^s.r := (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _)
  apply (exceptional_vector_order he hd).trans
  apply (Nat.pow_le_pow_left hd' _).trans
  rw [← Nat.pow_mul, Scales.P, ← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_left_comm, Nat.mul_comm 17408, pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)

/-- This form fits any internal scale above the fixed order maximum. -/
theorem Factors.vector_aut_of_bits (main : Factors) (hs : sporadicOrder ≤ s.d)
    (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T)
    (hb : Scales.vectorPadBits ≤ s.r) : Nat.card (MulAut T) ≤ s.P ^ 17408 := by
  rcases main T with h | hi
  · exact vector_models hd ha hb h
  have hle := (hi.order.trans hs).trans ((Nat.le_add_right _ 2).trans s.degree_le_P)
  exact raise_power (hi.aut_power.trans (Nat.pow_le_pow_left hle _)) (by decide)

theorem Factors.vector_aut (main : Factors) (hs : sporadicOrder ≤ s.d)
    (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T) :
    Nat.card (MulAut T) ≤ s.vectorPad.P ^ 17408 :=
  main.vector_aut_of_bits (hs.trans s.vectorPad_ge) hd.vectorPad ha s.vectorPad_bits

theorem Factors.vector_aut_clog (main : Factors) (hs : sporadicOrder ≤ s.d)
    (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T) :
    Nat.clog 2 (Nat.card (MulAut T)) ≤ 17408 * s.vectorPad.r ^ 2 :=
  power_clog (main.vector_aut hs hd ha)

theorem Factors.vector_aut_log (main : Factors) (hs : sporadicOrder ≤ s.d)
    (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T) :
    Nat.log 2 (Nat.card (MulAut T)) ≤ 17408 * s.vectorPad.r ^ 2 :=
  (Nat.log_le_clog _ _).trans (main.vector_aut_clog hs hd ha)

/-! ## Specialization to the classification in local models -/

theorem outer_order (main : CFSG) : OuterOrder.{0} Scale.outerPower :=
  main.factors.outer_order

theorem vector_aut_of_bits (main : CFSG) (hs : sporadicOrder ≤ s.d)
    (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T)
    (hb : Scales.vectorPadBits ≤ s.r) : Nat.card (MulAut T) ≤ s.P ^ 17408 :=
  main.factors.vector_aut_of_bits hs hd ha hb

theorem vector_aut (main : CFSG) (hs : sporadicOrder ≤ s.d)
    (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T) :
    Nat.card (MulAut T) ≤ s.vectorPad.P ^ 17408 :=
  main.factors.vector_aut hs hd ha

theorem vector_aut_clog (main : CFSG) (hs : sporadicOrder ≤ s.d)
    (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T) :
    Nat.clog 2 (Nat.card (MulAut T)) ≤ 17408 * s.vectorPad.r ^ 2 :=
  main.factors.vector_aut_clog hs hd ha

theorem vector_aut_log (main : CFSG) (hs : sporadicOrder ≤ s.d)
    (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T) :
    Nat.log 2 (Nat.card (MulAut T)) ≤ 17408 * s.vectorPad.r ^ 2 :=
  main.factors.vector_aut_log hs hd ha

end GI.CFSG
