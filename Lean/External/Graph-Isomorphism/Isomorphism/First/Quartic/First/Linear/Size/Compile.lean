module

public import Isomorphism.First.Quartic.First.Linear.Probe
public import Isomorphism.First.Quartic.First.Linear.Size.Formula
public import Isomorphism.First.Quartic.First.Linear.Size.Machine

@[expose] public section

/-!
# Compiling the numerical quotient test

The algebraic computation produces three integers and the candidate
question. The controller computes the exact size tests and chooses
whether to send that question. Its cost is polynomial in the algebraic
charge and the original input length, including the candidate word.
-/

noncomputable section

namespace GI.Quartic.Large.Linear

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary

structure QuotientData (k e : ℕ) (E : Domain) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (j : Internal d) (F : Frame j), F.Exact → E F → j.Compact →
    (j.tryLinear hd e).1 = none →
    ∀ s : State, Ports (6+(k+1)) s → s.reg 26 = Codec.nat.put d →
    RunsTo code (s.set 0 (shortWord F)) (s.set 0 (Size.packet F hd))
      (A*(2+d+F.actualFee hd e 0+(shortWord F).length)^b)

namespace Size

def controller (k : ℕ) (c : Rules) : Machine k (decideWord c) :=
  Classical.choice (machine k (decide_word c degree source))

theorem combine {x y : ℕ} (A b C e : ℕ) (hx : 1 ≤ x) (hy : y ≤ x + A*x^b) :
    1+A*x^b+C*y^e ≤ (1+A+C*(1+A)^e)*x^((1+b)*(1+e)) := by
  have h : x+A*x^b ≤ (1+A)*x^(1+b) := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.le_self_pow (by omega) _)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega)))
  rw [Nat.add_mul (1+A)]
  apply Nat.add_le_add
  · apply ((Nat.add_le_add_right hx _).trans h).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (Nat.le_mul_of_pos_right _ (by omega)))
  · apply (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (hy.trans h) e)).trans
    rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx
      (Nat.mul_le_mul_left _ (by omega))))

end Size

variable {k e : ℕ} {E : Domain}

def QuotientData.test (u : QuotientData k e E) (c : Rules) : QuotientTest k c e E where
  code := .seq u.code (Size.controller (k+1) c).code
  A := 1+u.A+(Size.controller (k+1) c).A*(1+u.A)^(Size.controller (k+1) c).b
  b := (1+u.b)*(1+(Size.controller (k+1) c).b)
  run := by
    intro d hd j F he hE hc hh s hs hd'
    have h := u.run d hd j F he hE hc hh s hs hd'
    have hl := Driver.register_length h 0
    rw [State.set_here,State.set_here] at hl
    have t := (Size.controller (k+1) c).run d (Size.packet F hd) s hs hd'
    rw [Size.decide_correct] at t
    apply (h.seq t).mono
    exact Size.combine _ _ _ _ (by omega) (by omega)

end GI.Quartic.Large.Linear
