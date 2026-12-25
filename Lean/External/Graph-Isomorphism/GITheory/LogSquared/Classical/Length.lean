module

public import GITheory.LogSquared.Classical.Markers
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# A single rational search length

The algorithm knows the order of the natural space and the dimension
of the input representation. It need not know the number of descent
steps, the flag or the list of auxiliary central characters.
-/

namespace GI.LogSquared.Classical.Twist.Data

def searchLength (a h : ℕ) := Nat.log a (h^768)

theorem search_volume {h : ℕ} (a : ℕ) (hh : 0 < h) :
    a ^ searchLength a h ≤ h^768 :=
  Nat.pow_log_le_self a (pow_ne_zero _ hh.ne')

theorem descent_volume {a h q s t : ℕ} (ha : a ≤ q^(2*s)) (hd : q^(s*t) ≤ h^4) :
    a^(96*t) ≤ h^768 := by
  calc
    _ ≤ (q^(2*s))^(96*t) := Nat.pow_le_pow_left ha _
    _ = (q^(s*t))^192 := by rw [← pow_mul,← pow_mul,show 2*s*(96*t) = s*t*192 by ring]
    _ ≤ (h^4)^192 := Nat.pow_le_pow_left hd _
    _ = _ := by rw [← pow_mul]

theorem search_long {a h q s t n m : ℕ} (ha : 1 < a) (hq : a ≤ q^(2*s))
    (hd : q^(s*t) ≤ h^4) (hn : n ≤ 23*t) (hm : m ≤ 2*t) :
    4*n + 2*m ≤ searchLength a h :=
  le_trans (by omega : 4*n + 2*m ≤ 96*t)
    (Nat.le_log_of_pow_le ha (descent_volume hq hd))

variable {G A I U : Type*} [Group G] [MulAction G A] [Fintype A]
    [MulAction G I] [MulAction G U] {h q s t n m : ℕ}

theorem Marked.search (hI : Marked G A I n) (hU : Marked G A U m)
    (ha : 1 < Fintype.card A) (hq : Fintype.card A ≤ q^(2*s)) (hd : q^(s*t) ≤ h^4)
    (hn : n ≤ 23*t) (hm : m ≤ 2*t) :
    Marked G A (Four I × Twice U) (searchLength (Fintype.card A) h) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact (hI.combined hU).pad (search_long ha hq hd hn hm)

end GI.LogSquared.Classical.Twist.Data
