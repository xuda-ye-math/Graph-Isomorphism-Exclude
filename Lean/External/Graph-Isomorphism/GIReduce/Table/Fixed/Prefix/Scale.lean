module

public import GIReduce.Table.Fixed.Prefix.Descend
public import GIReduce.Table.Fixed.Estimates.Radical.MarkedPrice

@[expose] public section

/-!
# A uniform scale for the quotient row solver

The number of marked points, the exponential in the local width
and the construction price each fit a monomial in P and the packet.
The new work exponent pays for the orbit solver while preserving the
allowed question family.
-/

namespace GI.Tables.Fixed.Prefix

open GI.Faithful GI.Bound GI.Tables.Fixed.Cost GI.Tables.Fixed.Radical

def majorant (r : Rates) (a : ℕ) : Monomial :=
  (PrimitiveCost.scale r 0).plus ((auxiliaryCap a).plus ((areaCap a).plus (markPrice r a)))

def fee (r : Rates) (a : ℕ) := PrimitiveCost.power (majorant r a) 20

def rates (r : Rates) (a : ℕ) := supplement r (fee r a)

variable {G H : Type} [Group G] [Group H] {s d n m u : ℕ}
    (R : Numbered d s G) (t : Tables.Input G) (r : Rates) (a : ℕ)

def W := (majorant r a).eval (Scales.mk d).P (t.measure R)

theorem bounds :
    L R r t ≤ W R t r a ∧
    (auxiliaryCap a).eval (Scales.mk d).P (Nat.clog 2 (t.measure R) + 1) ≤ W R t r a ∧
    (areaCap a).eval (Scales.mk d).P (t.measure R) ≤ W R t r a ∧
    (markPrice r a).eval (Scales.mk d).P (t.measure R) ≤ W R t r a := by
  have hm := t.min_measure R
  have hp := (Scales.mk d).P_pos
  have hn : 2 ≤ t.measure R := by omega
  have h : t.measure R ≤ 2 ^ (t.measure R - 1) := le_trans (by omega) (Binary.succ_le_pow _)
  have hl := Nat.clog_le_of_le_pow h
  have ha := (auxiliaryCap a).mono_size (Scales.mk d).P (by omega :
    Nat.clog 2 (t.measure R) + 1 ≤ t.measure R)
  have h₁ := Monomial.plus_eval (areaCap a) (markPrice r a) hp hn
  have h₂ := Monomial.plus_eval (auxiliaryCap a) ((areaCap a).plus (markPrice r a)) hp hn
  have h₃ := Monomial.plus_eval (PrimitiveCost.scale r 0)
    ((auxiliaryCap a).plus ((areaCap a).plus (markPrice r a))) hp hn
  unfold W majorant L PrimitiveCost.B
  omega

theorem reserve : W R t r a ^ 20 ≤ L R (rates r a) t := by
  have h := le_trans (by decide : 2 ≤ 16) (t.min_measure R)
  have hp := Monomial.plus_eval r.localPrice.work (fee r a) (Scales.mk d).P_pos h
  apply le_trans _ (PrimitiveCost.work R t (rates r a) 0)
  apply le_trans _ ((Nat.le_add_left _ _).trans hp)
  rw [fee,PrimitiveCost.power_eval,W]

variable {R} (S : Scope R H)

theorem orbit_bound (hk : n ≤ t.measure R ^ 4) (hg : S.gens.length ≤ t.measure R ^ 3)
    (hm : m ≤ W R t r a) :
    Label.Orbit.basis S r t m n ≤ W R t r a ^ 5 := by
  let w := W R t r a
  have hb := (bounds R t r a).1
  have hw : 16 ≤ w := (PrimitiveCost.lower R t r 0).trans hb
  have hp := (PrimitiveCost.packet R t r 0).trans hb
  have hh : w ≤ w ^ 4 := Nat.le_self_pow (by decide) _
  have h₁ : 16 ≤ w ^ 4 := hw.trans hh
  have h₂ : t.measure R ≤ w ^ 4 := hp.trans hh
  have h₃ : t.measure R ^ r.operation ≤ w ^ 4 := ((PrimitiveCost.op R t r 0).trans hb).trans hh
  have hs : s ≤ w := (degree R r t).trans hb
  have h₄ : s ^ 2 ≤ w ^ 4 := Size.up (by omega) (Nat.pow_le_pow_left hs 2) (by decide)
  have h₅ : n ≤ w ^ 4 := hk.trans (Nat.pow_le_pow_left hp _)
  have h₆ := hm.trans hh
  have h₇ : S.gens.length ≤ w ^ 4 :=
    Size.up (by omega) (hg.trans (Nat.pow_le_pow_left hp 3)) (by decide)
  apply le_trans _ (Size.mul (Size.one (by omega : 10 ≤ w)) (le_refl (w ^ 4)))
  unfold Label.Orbit.basis
  omega

end GI.Tables.Fixed.Prefix
