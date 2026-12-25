module

public import GIReduce.Vector.Affine.Induced.Index
public import GIReduce.Vector.Affine.Induced.Letters

@[expose] public section

/-!
# Uniform bounds for the short-domain calls and the position calls

Use the unrestricted binary solver at scale D = d + ⌈log₂ s⌉.
The ambient composition bound attached to its input is the
permutation domain itself and imposes no additional hypothesis.
-/

namespace GI.Vector.Affine.Price

open GI.Tables GI.Faithful GI.Faithful.Inflated GI.Vector.Affine.Frame

variable {d a k m s n D : ℕ}

def windowPower (a k c : ℕ) := 2 * Window.exponent (domainPower a k) c 1

def positionPower (a k : ℕ) := 12 + (2*indexPower a k + (max (letterPower k) 1+1))

variable {p c : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    (h : N.Envelope k s)

theorem base_two (hs : 16 ≤ s) : 2 ≤ projectedCap d s :=
  (by decide : 2 ≤ 16).trans (hs.trans (Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos))

include h in
theorem module_bound : N.dimension ≤ (Inflated.degree d s+2)^k := by
  apply (N.dimension_le h.card).trans
  rw [Inflated.degree,Nat.add_right_comm]

include h in
theorem small_domain :
    domainCost d a N.dimension ≤ ceiling (Inflated.degree d s) (domainPower a k) := by
  apply (domain (a := a) (Inflated.le d s) (module_bound h)).trans
  exact Nat.pow_le_pow_right (scale d s).P_pos (Nat.le_succ _)

include h in
theorem rate (E : Short.Engine) (hc : E.algorithm.Priced c) :
    Short.Rate E (domainCost d a N.dimension) (projectedCap d s ^ windowPower a k c) := by
  intro n hn x y
  rw [windowPower,pow_mul]
  exact (Short.priced x y (Short.degree_large h.large h.characteristic)
    (hn.trans (small_domain h)) E hc).trans (Nat.pow_le_pow_left (Short.scaled h.large) _)

include h in
theorem module_size : N.dimension ≤ projectedCap d s ^ 6 :=
  N.dimension_le_width.trans (h.width.trans (Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos) _))

include h in
theorem position :
    positionCost d a k (d+2+Nat.clog 2 s) N.dimension ≤ projectedCap d s ^ positionPower a k := by
  have hz := base_two (d := d) h.large
  have hd := (Fact.out (p := p.Prime)).two_le.trans h.characteristic
  have hi := (index (a := a) (Inflated.le d s) (hd.trans (Inflated.le d s))
    (module_bound h)).trans (Nat.pow_le_pow_left (Short.scaled h.large) _)
  rw [← pow_mul] at hi
  have hl : (Scales.mk d).F ≤ projectedCap d s :=
    Nat.le_mul_of_pos_right _ ((by decide : 0 < 16).trans_le h.large)
  have hb := (letters (k := k) (by omega : 1 ≤ d)).trans (Nat.pow_le_pow_left hl _)
  have hm := Nat.pow_le_pow_left (module_size h) 2
  rw [← pow_mul] at hm
  rw [Nat.add_right_comm d]
  exact Size.mul hm (Size.mul hi (Size.plus hz hb (Size.one (by omega : 1 ≤ projectedCap d s))))

end GI.Vector.Affine.Price
