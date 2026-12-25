module

public import GIReduce.Vector.Affine.Induced.Windows

@[expose] public section

/-!
# A uniform power for the principal affine solver

The exponent depends only on the fixed dimension exponent, the
small-automorphism exponent and the binary solver exponent. The
large constant from three-cycle recognition occurs only in the bound.
-/

namespace GI.Vector.Affine

open GI.Tables GI.Faithful GI.Faithful.Inflated

namespace Price

def buildPower :=
  let scans := 6 + 6*2
  let rounds := scans + 12
  max (max (max scans rounds + 1) (rounds + (max 12 1 + 1)) + 1)
    (scans+Job.listingExponent) + 1

def localPower := (max 1 (1+(1+6))+1) + ((max 6 1 + 1)*30)

def scalarPower (a k c : ℕ) :=
  max (13 + (max localPower (windowPower a k c)+1)) 1 + 1

variable {p d k s a c : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (h : N.Envelope k s)

include h

theorem degree_size : Fintype.card P ^ 2 ≤ projectedCap d s ^ 12 := by
  have hx : s ≤ projectedCap d s := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  rw [show 12 = 6*2 by decide,pow_mul]
  exact Nat.pow_le_pow_left (h.degree.trans (Nat.pow_le_pow_left hx 6)) 2

theorem build :
    Frame.buildCost d N.dimension (Fintype.card P) ≤ projectedCap d s ^ buildPower := by
  have hz := base_two (d := d) h.large
  have ho := Size.one (by omega : 1 ≤ projectedCap d s)
  have hm := module_size h
  have hm₂ := Nat.pow_le_pow_left hm 2
  rw [← pow_mul] at hm₂
  have hn := degree_size h
  have ha := Size.mul hm hm₂
  have hr := Size.mul ha hn
  have hs := Size.mul hr (Size.plus hz hn ho)
  have hl := Size.mul ha (Job.listing_le (d := d) h.large h.degree)
  exact Size.plus hz (Size.plus hz (Size.plus hz ha hr) hs) hl

theorem scalar :
    Frame.scalarCost d N.dimension (Fintype.card P) (projectedCap d s ^ windowPower a k c) ≤
      projectedCap d s ^ scalarPower a k c := by
  have hz := base_two (d := d) h.large
  have ho := Size.one (by omega : 1 ≤ projectedCap d s)
  have hm := module_size h
  have hd : max 1 d ≤ projectedCap d s := by
    have hw : d+1 ≤ (Scales.mk d).F := (Binary.succ_le_pow _).trans (Scales.mk d).W_le_F
    exact (show max 1 d ≤ d+1 by omega).trans (hw.trans
      (Nat.le_mul_of_pos_right _ ((by decide : 0 < 16).trans_le h.large)))
  have ht := Size.plus hz ho (Size.mul (Size.one hz) (Size.mul (Size.one hd) hm))
  have hu := Nat.pow_le_pow_left (Size.plus hz hm ho) 30
  rw [← pow_mul] at hu
  have hl := Size.mul ht hu
  exact Size.plus hz (Size.mul (Size.plus hz (degree_size h) ho)
    (Size.plus hz hl (le_refl (projectedCap d s ^ windowPower a k c)))) ho

end Price

open Price

def principalExponent (a k c : ℕ) :=
  max buildPower (max (max (positionPower a k) (windowPower a k c)+1) (scalarPower a k c)+1)+1

theorem principal_priced {d a c : ℕ} (E : Short.Engine) (H : Simple.ExceptionalAut.{0} d a)
    (k : ℕ) (hc : E.algorithm.Priced c) :
    (principal E H k).Priced (principalExponent a k c) := by
  intro p s _ P _ _ N h hn hs v w
  have hz := base_two (d := d) h.large
  refine (N.linear_bound E H _ hs hn v w (by omega : 1 < d+2+Nat.clog 2 s)
    (N.dimension_le h.card) (rate h E hc)).trans ?_
  exact Size.plus hz (build h) (Size.plus hz
    (Size.plus hz (position (a := a) h) (le_refl (projectedCap d s ^ windowPower a k c)))
    (scalar h))

end GI.Vector.Affine
