module

public import GITheory.Bound.Quartic.Scale
public import GITheory.Group.Primitive.Quartic.Simple
public import GIReduce.Table.Fixed.Estimates.Radical.Price

@[expose] public section

/-!
# Uniform enumeration of simple coordinates

The chart type measures its cutoff in powers of the original logarithmic
scale. Round the new binary exponent up to a multiple of that unit. Its
rounding loss is at most one request scale. The locator itself always
numbers the full simple group, with no recognition search.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Quartic GI.Simple GI.Tables.Fixed.Joint GI.Tables.Fixed.Radical

variable {d s k : ℕ} {H : Type} [Group H]

def exponent (d : ℕ) := 9409 * d ^ 2 / (Scales.mk d).r ^ 2 + 1

theorem cutoff_lower (d : ℕ) :
    2 ^ (9409 * d ^ 2) ≤ (Scales.mk d).P ^ exponent d := by
  rw [Scales.P,← pow_mul,exponent,Nat.mul_add,Nat.mul_one]
  apply Nat.pow_le_pow_right (by decide)
  have hp : 0 < (Scales.mk d).r ^ 2 := Nat.pow_pos (Scales.mk d).r_pos
  have := Nat.div_add_mod (9409 * d ^ 2) ((Scales.mk d).r ^ 2)
  have := Nat.mod_lt (9409 * d ^ 2) hp
  omega

theorem cutoff_upper (hd : 5 ≤ d) (b : ℕ) :
    (Scales.mk d).P ^ (exponent d + b) ≤ requestScale d ^ (9410 + b) := by
  rw [Scales.P,requestScale,← pow_mul,← pow_mul,exponent,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  apply Nat.pow_le_pow_right (by decide)
  have hr : (Scales.mk d).r ^ 2 ≤ d ^ 2 :=
    Nat.pow_le_pow_left (Nat.clog_le_of_le_pow (degree_pow hd)) _
  have he := Nat.mul_div_le (9409 * d ^ 2) ((Scales.mk d).r ^ 2)
  have := Nat.mul_le_mul_right b hr
  rw [Nat.mul_add (d ^ 2), Nat.mul_comm (d ^ 2) 9410]
  omega

theorem request_le_cutoff (d : ℕ) : requestScale d ≤ (Scales.mk d).P ^ exponent d :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_left _ (by decide))).trans
    (cutoff_lower d)

theorem automorphisms (d : ℕ) : ExceptionalAut.{0} d (exponent d) :=
  fun _ _ _ _ _ h _ _ => (simple_automorphisms h).trans (cutoff_lower d)

theorem seed_order {x : Section d s H} (w : x.Seed) : w.order ≤ requestScale d := by
  have : Finite H := Finite.of_injective x.base.action x.base.injective
  obtain ⟨f,hf⟩ := x.embeds w.split w.positive
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_perm,Nat.card_fin] at h
  rw [w.exact_order]
  exact h.trans (factorial_le_request _)

theorem numbered {x : Section d s H} (w : x.Seed) :
    w.order ≤ (Scales.mk d).P ^ sparseExponent (exponent d) 0 :=
  (seed_order w).trans ((request_le_cutoff d).trans
    (Nat.pow_le_pow_right (Scales.mk d).P_pos (by unfold sparseExponent; omega)))

def locator (r : Rates) (d : ℕ) : Locator d (exponent d) 0 where
  locate {_H} _ {s} x :=
    let w := x.seed
    (.numbered w.numbered (numbered w),
      CoordinateCost.atom (OrderLocator.initial r) s +
        w.preparation (exponent d) 0 (OrderLocator.initial r))

variable (r : Rates) (hd : 5 ≤ d)

theorem locator_eq : locator r d = OrderLocator.locate r hd (automorphisms d).order := by
  unfold locator OrderLocator.locate
  congr 1
  funext H inst s x
  simp only [Section.Seed.identifyOrder,dite_eq_left (numbered x.seed),zero_add]

def decompose (x : ImageTask d k) : Done x (exponent d) × ℕ :=
  let w := compute (locator r d) x
  (w.1,w.2 + (x.b ^ 2 + 1) ^ 2 * Cost.reserve (a := exponent d) r x)

theorem decompose_eq (x : ImageTask d k) :
    decompose r x = Cost.run r hd (automorphisms d).order x := by
  rw [decompose,locator_eq r hd]
  rfl

include hd in
theorem decompose_priced (x : ImageTask d k) :
    (decompose r x).2 ≤ (Cost.total r (exponent d)).eval (Scales.mk d).P x.N := by
  rw [decompose_eq r hd]
  exact Cost.priced _ _ _ _

end GI.Tables.Fixed.Quartic
