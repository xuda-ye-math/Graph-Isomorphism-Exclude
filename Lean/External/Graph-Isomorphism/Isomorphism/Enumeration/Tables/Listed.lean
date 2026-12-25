module

public import GITheory.Bound.Enumeration.Scale
public import GITheory.Bound.Enumeration.LocalFactor
public import GIReduce.Table.Fixed.Estimates.Radical.Price

@[expose] public section

/-!
# Numbered simple sections at the enumeration bound

An embedded simple section has at most `d!` elements. Classification
bounds the order of its automorphism group by the 20282nd power of
that order. The chart cutoff is rounded up to a multiple of the square
of the ceiling logarithm. The machine numbers only the actual section.
-/

namespace GI.Tables.Fixed.Enumeration

open GI.Enumeration GI.Simple GI.Tables.Fixed.Joint GI.Tables.Fixed.Radical

variable {d s k : ℕ} {H : Type} [Group H]

def exponent (d : ℕ) := 20282 * degreeExponent d / (Scales.mk d).r ^ 2 + 1

theorem log_square_le (hd : 5 ≤ d) : (Scales.mk d).r ^ 2 ≤ degreeExponent d :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (request_le_work hd)

theorem cutoff_lower (d : ℕ) :
    2 ^ (20282 * degreeExponent d) ≤ (Scales.mk d).P ^ exponent d := by
  rw [Scales.P, ← pow_mul, exponent, Nat.mul_add, Nat.mul_one]
  apply Nat.pow_le_pow_right (by decide)
  have hp : 0 < (Scales.mk d).r ^ 2 := Nat.pow_pos (Scales.mk d).r_pos
  have := Nat.div_add_mod (20282 * degreeExponent d) ((Scales.mk d).r ^ 2)
  have := Nat.mod_lt (20282 * degreeExponent d) hp
  omega

theorem cutoff_upper (hd : 5 ≤ d) (b : ℕ) :
    (Scales.mk d).P ^ (exponent d + b) ≤ workScale d ^ (20283 + b) := by
  rw [Scales.P,workScale,← pow_mul,← pow_mul,exponent,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  apply Nat.pow_le_pow_right (by decide)
  have hr := log_square_le hd
  have he := Nat.mul_div_le (20282 * degreeExponent d) ((Scales.mk d).r ^ 2)
  have := Nat.mul_le_mul_right b hr
  rw [Nat.mul_add (degreeExponent d), Nat.mul_comm (degreeExponent d) 20283]
  omega

theorem work_le_cutoff (d : ℕ) : workScale d ≤ (Scales.mk d).P ^ exponent d :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_left _ (by decide))).trans
    (cutoff_lower d)

theorem automorphisms (main : GI.CFSG.Factors) (d : ℕ) : ExceptionalAut.{0} d (exponent d) := by
  intro T _ _ _ _ h _ _
  refine (GI.Enumeration.Local.factor_automorphisms main h).trans ?_
  rw [workScale, ← Nat.pow_mul, Nat.mul_comm]
  exact cutoff_lower d

theorem seed_order {x : Section d s H} (w : x.Seed) : w.order ≤ workScale d := by
  have : Finite H := Finite.of_injective x.base.action x.base.injective
  obtain ⟨f,hf⟩ := x.embeds w.split w.positive
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_perm,Nat.card_fin] at h
  rw [w.exact_order]
  exact h.trans (factorial_le_work _)

theorem numbered {x : Section d s H} (w : x.Seed) :
    w.order ≤ (Scales.mk d).P ^ sparseExponent (exponent d) 0 :=
  (seed_order w).trans ((work_le_cutoff d).trans
    (Nat.pow_le_pow_right (Scales.mk d).P_pos (by unfold sparseExponent; omega)))

def locator (r : Rates) (d : ℕ) : Locator d (exponent d) 0 where
  locate {_H} _ {s} x :=
    let w := x.seed
    (.numbered w.numbered (numbered w),
      CoordinateCost.atom (OrderLocator.initial r) s +
        w.preparation (exponent d) 0 (OrderLocator.initial r))

variable (r : Rates) (hd : 5 ≤ d)

variable (main : GI.CFSG.Factors)

theorem locator_eq : locator r d = OrderLocator.locate r hd (automorphisms main d).order := by
  unfold locator OrderLocator.locate
  congr 1
  funext H inst s x
  simp only [Section.Seed.identifyOrder,dite_eq_left (numbered x.seed),zero_add]

def decompose (x : ImageTask d k) : Done x (exponent d) × ℕ :=
  let w := compute (locator r d) x
  (w.1,w.2 + (x.b ^ 2 + 1) ^ 2 * Cost.reserve (a := exponent d) r x)

theorem decompose_eq (x : ImageTask d k) :
    decompose r x = Cost.run r hd (automorphisms main d).order x := by
  rw [decompose,locator_eq r hd main]
  rfl

include hd main in
theorem decompose_priced (x : ImageTask d k) :
    (decompose r x).2 ≤ (Cost.total r (exponent d)).eval (Scales.mk d).P x.N := by
  rw [decompose_eq r hd main]
  exact Cost.priced _ _ _ _

end GI.Tables.Fixed.Enumeration
