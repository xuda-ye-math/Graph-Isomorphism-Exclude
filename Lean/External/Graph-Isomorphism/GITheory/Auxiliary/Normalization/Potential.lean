module

public import GITheory.Auxiliary.Normalization.Scale

@[expose] public section

/-!
# An integral potential for each active cell

Subtracting three units per cell pays for the two sign tests that can
become necessary after splitting an even cell. The second term pays
for repeated large-block restrictions even when no letter disappears.
-/

namespace GI.Auxiliary.Normalization

def gross (s v : ℕ) := (102 + 2*bits s)*v + 2*(2*v-threshold s)

def price (s v odd : ℕ) := gross s v - 3 + odd

variable {s v w a i j : ℕ}

theorem gross_mono (s : ℕ) (h : w ≤ v) : gross s w ≤ gross s v :=
  Nat.add_le_add (Nat.mul_le_mul_left _ h)
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ h) _))

theorem price_low (s v i : ℕ) : gross s v ≤ price s v i + 3 := by
  unfold price
  omega

theorem price_high (s : ℕ) (hv : 0 < v) (hi : i ≤ 1) :
    price s v i + 2 ≤ gross s v := by
  have hg : 3 ≤ gross s v := by
    unfold gross
    have h := Nat.le_mul_of_pos_right (102 + 2*bits s) hv
    omega
  unfold price
  omega

theorem price_cap (s : ℕ) (hv : 0 < v) (hi : i ≤ 1) :
    price s v i ≤ (106+2*bits s)*v := by
  have hh := price_high s hv hi
  unfold gross at hh
  rw [Nat.add_mul] at hh ⊢
  omega

theorem delete (s i : ℕ) (hv : 0 < v) :
    97*v + 2*bits s*v + 1 ≤ price s v i := by
  have h := price_low s v i
  unfold gross at h
  rw [Nat.add_mul] at h
  omega

theorem subdivide (s k : ℕ) (hv : 0 < v) (hw : 0 < w) (hi : i ≤ 1) (hj : j ≤ 1) :
    price s v i + price s w j + 1 ≤ price s (v+w) k := by
  have ha := price_high s hv hi
  have hb := price_high s hw hj
  have hc := price_low s (v+w) k
  unfold gross at ha hb hc
  rw [Nat.mul_add] at hc
  omega

theorem compress (s i : ℕ) (ha : 0 < a) (hv : 2*a ≤ v) (hj : j ≤ 1) :
    bits s*v + price s a j + 1 ≤ price s v i := by
  have ha' := price_high s ha hj
  have hv' := price_low s v i
  have h := Nat.mul_le_mul_left (bits s) hv
  unfold gross at ha' hv'
  rw [Nat.add_mul,mul_assoc] at ha' hv'
  rw [← Nat.mul_assoc,Nat.mul_comm (bits s) 2,Nat.mul_assoc] at h
  omega

theorem large (s i : ℕ) (ha : 2 ≤ a) (hw : threshold s ≤ w) :
    threshold s*a + a * price s w 1 + 1 ≤ price s (a*w) i := by
  have hp := threshold_pos s
  have haw : w ≤ a*w := Nat.le_mul_of_pos_left w (by omega)
  have h1 := Nat.mul_le_mul_left a (price_high s (hp.trans_le hw) (by decide : 1 ≤ 1))
  have h2 := price_low s (a*w) i
  have h3 := Nat.mul_le_mul_left (threshold s) ha
  have e (x : ℕ) (h : threshold s ≤ x) :
      gross s x + 2*threshold s = (106+2*bits s)*x := by
    unfold gross
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have h4 := congrArg (a * ·) (e w hw)
  have h5 := e (a*w) (hw.trans haw)
  rw [Nat.mul_add] at h1 h4
  rw [Nat.mul_left_comm a (106+2*bits s), Nat.mul_left_comm a 2, Nat.mul_comm a (threshold s)] at h4
  omega

end GI.Auxiliary.Normalization
