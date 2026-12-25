module

public import GITheory.FPT.Factors
public import GITheory.FPT.Sporadic
public import GITheory.Group.Height.Proper.Power

@[expose] public section

/-!
# Two consequences of the classification premise

A fixed sporadic constant suffices for estimates that depend only on existence
of an absolute degree exponent. The direct generation argument keeps the smaller
automorphism exponent independent even of that constant.
-/

namespace GI.CFSG

open Simple

/-- An absolute exponent, independent of the parameter and of the input size. -/
noncomputable def rootExponent : ℕ :=
  max (248 ^ 2) (Nat.clog 2 sporadicOrder)

theorem sporadicOrder_le : sporadicOrder ≤ 2 ^ rootExponent :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem Factors.sizeCase (h : Factors) (T : Type) [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] : SizeCase T rootExponent := by
  rcases h T with (ha | hc | he) | hi
  · exact Or.inl ha
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (he.bounded.mono (le_max_left _ _)))
  · exact Or.inr (Or.inr (.of_small (hi.order.trans sporadicOrder_le)))

theorem Factors.remaining {d : ℕ} (h : Factors) :
    RemainingAut.{0} d 128 ((2 * rootExponent) ^ 2) := by
  intro T _ _ _ _ hd ho ha hl hs hw
  rw [max_self] at ho
  exact (h.sizeCase T).remaining hd ho ha hl hs hw

theorem Factors.aut {d : ℕ} (h : Factors) :
    ExceptionalAut.{0} d (max 17408 ((2 * rootExponent) ^ 2)) := by
  have hu := (h.remaining (d := d)).aut
  rw [← max_assoc, ← max_assoc, show max (max ((max 128 128 : ℕ) ^ 2) 64) 17408 = 17408 by decide] at hu
  exact hu

/-- At parameter values above the sporadic orders we can reuse the original
degree exponent by the small-order test itself. -/
theorem Factors.remaining_of_le {d : ℕ} (h : Factors) (hd : sporadicOrder ≤ d) :
    RemainingAut.{0} d 128 ((2 * 248 ^ 2) ^ 2) := by
  intro T _ _ _ _ he ho ha hl hs hw
  rw [max_self] at ho
  rcases h T with hT | ht
  · have hc : SizeCase T (248 ^ 2) := hT.imp_right (Or.imp_right ExceptionalFactor.bounded)
    exact hc.remaining he ho ha hl hs hw
  · exact (ho.not_ge ((ht.order.trans hd).trans (Nat.le_self_pow (by decide : 128 ≠ 0) _))).elim

theorem Factors.aut_of_le {d : ℕ} (h : Factors) (hd : sporadicOrder ≤ d) :
    ExceptionalAut.{0} d (max 17408 ((2 * 248 ^ 2) ^ 2)) :=
  (h.remaining_of_le hd).aut

private theorem extend_power {T : Type} [Group T] [Finite T] {m n : ℕ}
    (h : Nat.card (MulAut T) ≤ Nat.card T ^ m) (hn : m ≤ n) :
    Nat.card (MulAut T) ≤ Nat.card T ^ n :=
  h.trans (Nat.pow_le_pow_right Nat.card_pos hn)

/-- A nonalternating perfect simple group has at most this many automorphisms.
The exponent is exactly the one used by the existing proper-subgroup estimate. -/
theorem Factors.aut_power (h : Factors) {T : Type} [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] (ha : ¬ NaturalAlternating T) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 20282 := by
  rcases h T with (hn | hc | he) | hi
  · exact (ha hn).elim
  · exact extend_power hc.aut_power (by decide : 2+2*128 ≤ 20282)
  · rcases he with hm | ⟨hr, -⟩
    · exact hm.aut_power
    exact extend_power hr.aut_power (by decide : 2+2*52^2 ≤ 20282)
  · exact extend_power hi.aut_power (by decide : 12 ≤ 20282)

/-! ## Specialization to the classification in local models -/

theorem sizeCase (h : CFSG) (T : Type) [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] : SizeCase T rootExponent :=
  h.factors.sizeCase T

theorem remaining {d : ℕ} (h : CFSG) :
    RemainingAut.{0} d 128 ((2 * rootExponent) ^ 2) :=
  h.factors.remaining

theorem aut {d : ℕ} (h : CFSG) :
    ExceptionalAut.{0} d (max 17408 ((2 * rootExponent) ^ 2)) :=
  h.factors.aut

theorem remaining_of_le {d : ℕ} (h : CFSG) (hd : sporadicOrder ≤ d) :
    RemainingAut.{0} d 128 ((2 * 248 ^ 2) ^ 2) :=
  h.factors.remaining_of_le hd

theorem aut_of_le {d : ℕ} (h : CFSG) (hd : sporadicOrder ≤ d) :
    ExceptionalAut.{0} d (max 17408 ((2 * 248 ^ 2) ^ 2)) :=
  h.factors.aut_of_le hd

theorem aut_power (h : CFSG) {T : Type} [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] (ha : ¬ NaturalAlternating T) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 20282 :=
  h.factors.aut_power ha

end GI.CFSG
