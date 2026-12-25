module

public import GIReduce.Bound.Ordinary.Elementary.Mass
public import GIReduce.Bound.Ordinary.Perfect.Price

@[expose] public section

/-!
# Uniform structural bounds for a large elementary step

A fixed power of the original size and the parameter factor covers
all local requests and small affine calls. The step uses only a
polynomial number of large simple calls. Their processing is separate.
-/

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Faithful.Inflated GI.Vector.Affine.Large GI.Bound GI.Tables

def rateExponent (b : ℕ) := max 41 (2*b) + 1
def workExponent (b : ℕ) := max 1 (7 + rateExponent b) + 1
def localPrice (b : ℕ) := Perfect.raise ⟨1,13⟩ (workExponent b)
def callPrice : Monomial := ⟨0,13*6⟩

variable {d k b s : ℕ}

theorem rate_bound (hs : 16 ≤ s) : rate d s b ≤ projectedCap d s ^ rateExponent b := by
  have hx : s ≤ projectedCap d s := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have h₂ : 2 ≤ projectedCap d s := by omega
  have ht : projectedCap d (s^2) ≤ projectedCap d s ^ 2 := by
    rw [projectedCap,projectedCap,mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have hp := Nat.pow_le_pow_left ht b
  rw [← pow_mul] at hp
  have hf := Size.plus h₂ (Nat.pow_le_pow_left hx 12)
    (Size.one (by omega : 3 ≤ projectedCap d s))
  exact Size.plus h₂ (Size.plus h₂ (le_refl (_^40)) hf) hp

theorem budget_bound (hs : 16 ≤ s) :
    1 + budget d s b (s^6) ≤ projectedCap d s ^ workExponent b := by
  have hx : s ≤ projectedCap d s := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have h₂ : 2 ≤ projectedCap d s := by omega
  have hw : max 1 (s^6) ≤ projectedCap d s ^ 6 := by
    rw [max_eq_right (Nat.one_le_pow _ _ (by omega : 0 < s))]
    exact Nat.pow_le_pow_left hx _
  exact Size.plus h₂ (Size.one (by omega)) (Size.mul (Size.mul (Size.one h₂) hw) (rate_bound hs))

variable {j : Internal d} {hd : 5 ≤ d} {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (hb : j.cover.denominator ≤ B.group) (A : AffineSolver d k) (ha : A.Priced b)
    (z : (j.single hd).Pairs) (f : Answers B U k)

theorem priced :
    (step hb A ha z).localCost f ≤ (localPrice b).eval (Scales.mk d).F j.measure := by
  rw [localPrice,Perfect.raise_eval,Monomial.eval,pow_one]
  exact ((work hb A ha z f).trans (budget_bound (j.single hd).min_measure)).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (j.single_size hd)) _)

theorem calls_priced :
    ((step hb A ha z).requests f).length ≤ callPrice.eval (Scales.mk d).P j.measure := by
  rw [callPrice,Monomial.eval,pow_zero,one_mul,pow_mul]
  exact (calls hb A ha z f).trans (Nat.pow_le_pow_left (j.single_size hd) _)

end GI.Faithful.Ordinary.Elementary
