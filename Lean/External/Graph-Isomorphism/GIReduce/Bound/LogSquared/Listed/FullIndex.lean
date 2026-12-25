module

public import GIReduce.Bound.LogSquared.Listed.Period

@[expose] public section

/-! # Small log order of the entire packed image, including the cyclic part -/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer
variable {d N j k : ℕ}

theorem full_order (t : TopQuestion d) (h : SmallIndex j N t) :
    Nat.card t.J.cover.denote ≤ 2 ^ (t.J.logIndex + (d+1) * Nat.clog 2 N) := by
  have hn := t.degree_le.trans h.1
  calc
    _ = t.J.subgroup.index * Nat.card t.J.subgroup := t.J.subgroup.index_mul_card.symm
    _ ≤ 2 ^ t.J.logIndex * (2 ^ Nat.clog 2 N) ^ (d+1) := by
      apply Nat.mul_le_mul
      · rw [Subgroup.index_eq_card]
        exact Nat.le_pow_clog (by decide) _
      · exact (smooth_kernel t.J (by omega : t.J.degree ≤ N) (by omega)).trans
          (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
    _ = _ := by rw [pow_add 2 t.J.logIndex, Nat.mul_comm (d+1), pow_mul]

theorem full_index (t : TopQuestion d) (hd : 5 ≤ d) (h : SmallIndex j N t) :
    (single t hd).J.logIndex ≤ t.q * (t.J.logIndex + (d+1)*Nat.clog 2 N + t.q) := by
  rw [log_eq _ rfl]
  apply Nat.clog_le_of_le_pow
  apply (card t).trans
  rw [Wreath.card,Nat.card_fin,Nat.mul_comm t.q,pow_mul,pow_add,mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (full_order t h) _)
    ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))

theorem packed (t : TopQuestion d) (hd : 5 ≤ d) (h : SmallIndex j N t) :
    SmallIndex (j+6) (N^195) (single t hd) := by
  let m := d + 2 + Nat.clog 2 N
  have hm : 2 ≤ m := by unfold m; omega
  have hu : t.J.logIndex + (d+1)*Nat.clog 2 N ≤ m * (t.J.logIndex + m) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega))
      (Nat.mul_le_mul (by unfold m; omega) (by unfold m; omega))
  have ha := hu.trans (log_raised hm le_rfl h.2)
  have hs := log_raised hm (t.short.trans (by unfold m; omega)) ha
  exact ⟨(single_size t hd).trans (Nat.pow_le_pow_left h.1 _),
    ((full_index t hd h).trans hs).trans (Nat.pow_le_pow_left
      (Nat.add_le_add_left (Nat.clog_mono_right _ (Nat.le_self_pow (by decide) _)) _) _)⟩

end GI.LogSquared.Listed
