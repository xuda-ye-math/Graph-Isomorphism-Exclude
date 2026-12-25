module

public import GITheory.Table.Fixed.Alternating.Bits
public import GIReduce.Table.Fixed.Estimates.Search.Units

@[expose] public section

/-!
# Operation counts for three-cycle search

The domain degree is at most b and generator lists have length at
most b². The first term covers quotient exposure. There are at most
d descent levels. Each level scans a stabilizer transversal, computes
b² derived subgroups, and takes two normal pieces. The terminal
regular orbit is paid once, at its actual length m. Each candidate
gets a separate bounded conjugacy search. A quadratic charge in the
integer width covers numerical comparisons and schoolbook products.
-/

namespace GI.Tables.Fixed.Recognition.Work

open GI.Bound

def level (b d m : ℕ) :=
  ((b^2 + 4*b + 8) * SplitWork.probe b + 2*b * AtomSearch.level b) +
    ((d+2)^2 + m)

def tests (b d m : ℕ) :=
  (b^2 + b^4 + m) * (AtomSearch.traverse b (d^3) + d + 8)

def operations (b d m : ℕ) :=
  (AtomSearch.units b + (d+2) * level b d m) + (AtomSearch.traverse b m + tests b d m)

def units (b d m : ℕ) := operations b d m * Bits.width b d ^ 2

variable {b d m N : ℕ} (hN : 16 ≤ N) (hb : b ≤ N) (hd : d+2 ≤ N) (hm : m ≤ N)

include hN hb hd in
theorem width_bound : Bits.width b d ≤ N^5 := by
  have h : 2 ≤ N := by omega
  have hc : 100 ≤ N^2 := le_trans (by decide : 100 ≤ 16^2) (Nat.pow_le_pow_left hN _)
  have hd' : d ≤ N := by omega
  have ht := Size.add h (Nat.pow_le_pow_left hb 2) (Nat.pow_le_pow_left hd' 2)
  exact Size.plus h (Size.add h ht (Size.mul hc (Size.one hd'))) (Size.one (show 8 ≤ N by omega))

include hN hb hd hm

theorem level_bound : level b d m ≤ N^31 := by
  have h : 2 ≤ N := by omega
  have h₈ := Size.one (show 8 ≤ N by omega)
  have h₄ := Size.mul (Size.one (show 4 ≤ N by omega)) (Size.one hb)
  have hc := Size.plus h (Size.add h (Nat.pow_le_pow_left hb 2) h₄) h₈
  have he := Size.mul hc (AtomSearch.probe_bound hN hb)
  have hp := Size.mul (Size.mul (Size.one h) (Size.one hb)) (AtomSearch.level_bound hN hb)
  exact Size.plus h (Size.plus h he hp) (Size.plus h (Nat.pow_le_pow_left hd 2) (Size.one hm))

theorem tests_bound : tests b d m ≤ N^23 := by
  have h : 2 ≤ N := by omega
  have hd' : d ≤ N := by omega
  have hc := Size.plus h (Size.plus h (Nat.pow_le_pow_left hb 2)
    (Nat.pow_le_pow_left hb 4)) (Size.one hm)
  have ht := AtomSearch.traverse_bound hN hb (Nat.pow_le_pow_left hd' 3)
  exact Size.mul hc (Size.plus h (Size.plus h ht (Size.one hd')) (Size.one (show 8 ≤ N by omega)))

theorem operations_bound : operations b d m ≤ N^34 := by
  have h : 2 ≤ N := by omega
  have hi := Size.add h (AtomSearch.units_bound hN hb) (Size.mul (Size.one hd)
    (level_bound hN hb hd hm))
  have he := AtomSearch.traverse_bound hN hb (Size.one hm)
  exact Size.plus h hi (Size.plus h he (tests_bound hN hb hd hm))

theorem units_bound : units b d m ≤ N^44 := by
  have hw := width_bound hN hb hd
  rw [units,sq]
  exact Size.mul (operations_bound hN hb hd hm) (Size.mul hw hw)

end GI.Tables.Fixed.Recognition.Work
