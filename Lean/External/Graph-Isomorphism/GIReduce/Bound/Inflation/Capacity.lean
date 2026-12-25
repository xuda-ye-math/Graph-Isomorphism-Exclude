module

public import GIReduce.Bound.Inflation.Wreath

@[expose] public section

/-!
# A common packet capacity

Take the maximum of the ordinary layer allowance and the inflated
direct threshold plus two. A fixed power of this number bounds both
directions of every faithful request. The large absolute exponent
from alternating recognition is used only in the proof of its cost.
-/

namespace GI.Faithful.Inflated

open GI.Faithful.Layer GI.Tables GI.Tables.Fixed.Recognition GI.Simple

variable {d k a N : ℕ} {t : TopQuestion d}

def capacity (d k a N : ℕ) :=
  max (Layer.allowance d N) (ceiling (degree d N) (exponentNeeded k a) + 2)

def capacityExponent (k a : ℕ) := max 1 (64*(exponentNeeded k a + 2))

theorem base_le (d k a N : ℕ) : allowance d N ≤ capacity d k a N := le_max_left _ _

theorem enough (h : t.measure ≤ N) : 16 ≤ capacity d k a N :=
  (Layer.min t h).trans (base_le _ _ _ _)

theorem parameter_le (d k a N : ℕ) : (scale d N).P ≤ capacity d k a N :=
  (Nat.le_self_pow (show exponentNeeded k a + 1 ≠ 0 by omega) _).trans
    ((Nat.le_add_right _ 2).trans (le_max_right _ _))

theorem degree_le (d k a N : ℕ) : d + 2 ≤ capacity d k a N :=
  (Nat.add_le_add_right (le d N) 2).trans
    ((scale d N).degree_le_P.trans (parameter_le _ _ _ _))

theorem threshold_le (d k a N : ℕ) :
    (Scales.mk d).P ^ sparseExponent a 0 ≤ capacity d k a N := by
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (Nat.le_add_right _ 2)
  exact (Nat.pow_le_pow_left (parameter d N) _).trans
    (Nat.pow_le_pow_right (scale d N).P_pos (by unfold exponentNeeded; omega))

theorem capacity_bound (hd : 5 ≤ d) (hn : 2 ≤ N) :
    capacity d k a N ≤ (allowance d N)^capacityExponent k a := by
  have ha : 2 ≤ allowance d N :=
    hn.trans ((Nat.le_self_pow (by decide : 26 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos))
  refine max_le (Size.up ha (Size.one le_rfl) (le_max_left _ _)) ?_
  have hz := Nat.pow_le_pow_left (parameter_bound hd hn) (exponentNeeded k a + 1)
  rw [← pow_mul] at hz
  exact Size.up ha (Size.plus ha hz (Size.one ha)) (by unfold capacityExponent; omega)

def listingExponent := max cutoff 8 + 1

theorem degree_packet (h : t.measure ≤ N) :
    t.J.degree + 1 ≤ capacity d k a N := by
  have hd := t.degree_le
  exact (show t.J.degree + 1 ≤ t.measure by omega).trans ((Layer.large t h).trans (base_le _ _ _ _))

theorem listing_le (h : t.measure ≤ N) :
    listingBound d t.J.degree ≤ (capacity d k a N)^listingExponent := by
  have h₂ : 2 ≤ capacity d k a N := (by decide : 2 ≤ 16).trans (enough h)
  have hs := (Nat.le_succ _).trans (degree_packet (k := k) (a := a) h)
  have hx := Nat.pow_le_pow_left (Size.mul (Size.one h₂) (Size.one hs)) 4
  rw [← pow_mul] at hx
  exact Size.plus h₂ (Nat.pow_le_pow_left (degree_le _ _ _ _) _) hx

theorem recognition_le {B U : Slice t.J} (w : PerfectStep B U)
    (hd : 5 ≤ d) (bound : ExceptionalOrder.{0} d a) (h : t.measure ≤ N) :
    (w.recover hd bound).2 ≤ (capacity d k a N)^(listingExponent*44) := by
  have he : capacity d k a N ≤ (capacity d k a N)^listingExponent :=
    Nat.le_self_pow (by unfold listingExponent; omega) _
  rw [pow_mul]
  exact w.search_bound hd bound ((enough h).trans he) ((degree_packet h).trans he)
    ((degree_le _ _ _ _).trans he) (listing_le h)

end GI.Faithful.Inflated
