module

public import GITheory.Vector.Weights.Mass

@[expose] public section

/-!
# Pay for every step by a drop in the remaining weight

The selected part is deleted even when additional positions also
disappear. If this part is short, the whole class disappears. The
inequality is additive, so it applies before any bound on depth.
-/

namespace GI.Selection

open Primitive

variable {X : Type} [Fintype X] (w : X → ℕ) (s : Scales) {a t : ℕ}
variable [DecidableEq X] (K J : Finset X)

theorem removed_weight (hk : Disjoint K J) (hj : J ⊆ same w a) :
    omegaSum (fun x : K => w x.val) + J.card * height a ≤ omegaSum w := by
  have h : ∑ x ∈ J, height (w x) = J.card * height a :=
    Finset.sum_const_nat fun x hx => congrArg height ((same_iff w x).mp (hj hx))
  rw [omega_kept,← h,← Finset.sum_union hk,omegaSum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

def fee (s : Scales) (a f : ℕ) := f*height a + s.r^4

def payment := 1 + fullFactor

theorem mass_decrease (hd : 2 ≤ s.d) (ha : 0 < a) (ht : a ≤ 100000*s.r^2)
    (hk : Disjoint K J) (hj : J ⊆ same w a) (he : (same w a).Nonempty)
    (hf : target s.d a ≤ J.card ∨ same w a ⊆ J) :
    payment * mass (fun x : K => w x.val) s + fee s a J.card ≤ payment * mass w s := by
  have hw := removed_weight w K J hk hj
  rcases hf with hf|hf
  · have hc := Nat.mul_le_mul_right (s.r^4) (Finset.card_le_card (kinds_kept w K))
    have h := Nat.mul_le_mul_left payment (Nat.add_le_add hw hc)
    have hq := full_payment s hd ha ht hf
    unfold mass fee
    rw [add_right_comm (omegaSum _) (_ * height _),mul_add payment (_+_)] at h
    refine le_trans ?_ h
    exact Nat.add_le_add_left (by rw [payment,add_mul,one_mul]; exact Nat.add_le_add_left hq _) _
  · have hc := Nat.mul_le_mul_right (s.r^4)
      (show (kinds (fun x : K => w x.val)).card + 1 ≤ (kinds w).card from
        kinds_lost w K he (Disjoint.mono_right hf hk))
    have h := Nat.mul_le_mul_left payment (Nat.add_le_add hw hc)
    rw [add_mul,one_mul,add_add_add_comm,mul_add payment (_ + _)] at h
    exact le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _
      (show 0 < payment from by unfold payment; omega)) _) h

end GI.Selection
