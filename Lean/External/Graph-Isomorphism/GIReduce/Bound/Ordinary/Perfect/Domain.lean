module

public import GIReduce.Bound.Ordinary.Perfect.Multiplicity
public import GIReduce.Bound.Ordinary.Linear.Mean

@[expose] public section

/-!
# A faithful diagonal question at the original group parameter

The degree of the permutation representation can grow with the
number of factors. The composition bound stays at d since the
coordinate group is an image of the actual quotient.
-/

namespace GI.Faithful.Ordinary.Perfect

open GI.Bound GI.Faithful.Layer GI.Simple GI.Faithful.Inflated

variable {d a : ℕ} (t : TopQuestion d) {B U : Slice t.J} {w : PerfectStep B U}
    (D : w.Action a)

def numbered : Numbered d (t.q + t.q * D.n) (Target t D) where
  action := (number t D 1).action
  injective := (number t D 1).injective
  gens := (number t D 1).gens
  generated := (number t D 1).generated
  classBound := by
    have h : GammaHat d B.cover.denote := (B.enlarge w.above).classBound
    exact Wreath.gammaHat (GammaHat.of_surjective _ D.act.rangeRestrict_surjective h)
      (by simpa using t.short)

abbrev request (z : GeneratorCoset (t.Source × t.Source)) :=
  test (numbered t D) (image t D) z

def power (a : ℕ) := sparseExponent a 0 + 3

def dimension (a : ℕ) : Monomial := ⟨power a,2⟩

def bits (a : ℕ) : Monomial := (Monomial.mk 0 70).substitute (dimension a)

def base (a : ℕ) (c : Rules) : Monomial := c.base.product ⟨power a,0⟩

private theorem width_bound {p m n u : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hn : n ≤ m * p^u) : (1+1*n)+(1+1*n)+2 ≤ m * p^(u+3) := by
  have h : 1 ≤ m * p^u := Nat.mul_pos hm (Nat.pow_pos (by omega))
  rw [pow_add,← Nat.mul_assoc]
  have h₈ := Nat.mul_le_mul_left (m * p^u) (Nat.pow_le_pow_left hp 3)
  apply le_trans _ h₈
  norm_num
  omega

variable {j : Internal d} (F : Frame j) (hd : 5 ≤ d) (c : Rules)
    {L V : Slice (j.single hd).J} (v : PerfectStep L V)
    (bound : ExceptionalOrder.{0} d a)

def Narrow : Prop :=
  v.multiplicity ≤ (F.meanCount hd + 1) * c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)

instance narrowTest : Decidable (Narrow F hd c v) := by
  unfold Narrow
  infer_instance

abbrev testOne (z : GeneratorCoset ((j.single hd).Source × (j.single hd).Source)) :=
  request (j.single hd) (v.recover hd bound).1 z

variable (z : GeneratorCoset ((j.single hd).Source × (j.single hd).Source))

theorem degree_packet :
    (testOne hd v bound z).degree + 2 ≤ (dimension a).eval (Scales.mk d).P j.measure := by
  have hn : v.multiplicity ≤ j.measure^2 := v.layer_bound.trans j.logOrder_le_measure
  rw [dimension,Monomial.eval,Nat.mul_comm]
  exact width_bound (Scales.mk d).two_le_P (Nat.pow_pos ((by decide : 1 ≤ 16).trans j.min_measure))
    ((v.recovered_degree hd bound).trans (Nat.mul_le_mul_right _ hn))

theorem packet_bits :
    (testOne hd v bound z).measure^14 ≤ (bits a).eval (Scales.mk d).P j.measure := by
  rw [bits,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul,
    show 70 = 5*14 by decide,pow_mul]
  exact Nat.pow_le_pow_left ((test_size _ _ _).trans
    (Nat.pow_le_pow_left (degree_packet hd v bound z) 5)) _

theorem local_degree (h : Narrow F hd c v) :
    (testOne hd v bound z).degree + 1 ≤ (F.maxLog + 1) *
      (base a c).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  unfold Narrow at h
  rw [F.meanCount_eq] at h
  rw [base,Monomial.product_eval,show (Monomial.mk (power a) 0).eval (Scales.mk d).P
    (Nat.clog 2 j.measure + 1) = (Scales.mk d).P ^ power a by simp [Monomial.eval],
    ← Nat.mul_assoc]
  have hu := h.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ F.mean_bound))
  exact (Nat.le_succ _).trans <| width_bound (Scales.mk d).two_le_P
    (Nat.mul_pos (Nat.succ_pos _) (c.base.pos (Scales.mk d).P_pos (Nat.succ_pos _)))
    ((v.recovered_degree hd bound).trans (Nat.mul_le_mul_right _ hu))

end GI.Faithful.Ordinary.Perfect
