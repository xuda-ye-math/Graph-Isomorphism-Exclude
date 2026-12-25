module

public import GIReduce.Table.Fixed.Estimates.Search.Atom

@[expose] public section

/-!
# Charges for the atom search

These count the table reduction's existing elementary operations,
including a sift at the supplied packet rate. The parameter b is an
upper bound for all degrees along one path. Input generator lists
have length at most b². Compression, taking stabilizers and generating
normal closures restore that bound before a recursive call.

A traversal of at most m elements uses m expansion rounds. The
centralizer visits b source points, tries b target points per visit,
then imposes at most b(2b²+1) point images. Each image is imposed with
an orbit search and a compressed point stabilizer. Listing a pair
centralizer uses at most b² cosets with traversal cap b³ in each.
-/

namespace GI.Tables.Fixed.AtomSearch

open GI.Service GI.Bound

def letters (b : ℕ) := 4*b^2

def traverse (b m : ℕ) := m * (m * letters b)^2

def visit (b : ℕ) := b * (b * ((b * letters b + 1) *
  (traverse b b + SplitWork.probe b)) + SplitWork.probe b)

def pairs (b : ℕ) := b^2 * (visit b + traverse b (b^3)) + b^5 * SplitWork.probe b

/-- At most b² merge passes, at most b² trial pairs per pass, and
b² closure passes on b² candidate pairs for each trial. -/
def blocks (b : ℕ) := (b^2+1)^2 * b^4 * (4+b+2*b^2)

/-- The derived subgroup iterations and the extra normal closures at
one degree all use the same generator and membership budget. -/
def level (b : ℕ) := (pairs b + visit b) + (blocks b + (b^2+8) * SplitWork.probe b)

/-- The first term covers at most b quotient reductions. The second
covers at most b² proper subgroup descents. At each descent the normal
piece search visits at most b degrees, followed by membership, prime
factor tests and repeated squaring on at most b²+1 bits. -/
def units (b : ℕ) :=
  b * (b * traverse b b + 8 * SplitWork.probe b) +
  b^2 * (b * level b + (SplitWork.probe b + 4*b^2))

variable {b N : ℕ} (hN : 16 ≤ N) (hb : b ≤ N)

include hN hb

theorem letters_bound : letters b ≤ N^3 :=
  Size.mul (Size.one (show 4 ≤ N by omega)) (Nat.pow_le_pow_left hb 2)

theorem traverse_bound {m k : ℕ} (hm : m ≤ N^k) :
    traverse b m ≤ N^(k + ((k+3) + (k+3))) := by
  have hi := Size.mul hm (letters_bound hN hb)
  rw [traverse,pow_two]
  exact Size.mul hm (Size.mul hi hi)

theorem probe_bound : SplitWork.probe b ≤ N^12 := by
  have h : 2 ≤ N := by omega
  have h₂ := Nat.pow_le_pow_left hb 2
  have h₁ := Size.one (show 1 ≤ N by omega)
  have hw : SplitWork.working b ≤ N^7 :=
    Size.plus h (Size.plus h h₂ (Size.mul (Size.mul (Size.one h) h₂) h₂)) h₁
  exact Size.plus h (Size.plus h (Size.mul (Size.plus h h₂ h₁) hw) h₂)
    (Size.one (show 6 ≤ N by omega))

theorem visit_bound : visit b ≤ N^21 := by
  have h : 2 ≤ N := by omega
  have h₁ := Size.one hb
  have ht := Size.plus h (traverse_bound hN hb h₁) (probe_bound hN hb)
  have hr := Size.plus h (Size.mul h₁ (letters_bound hN hb)) (Size.one (show 1 ≤ N by omega))
  exact Size.mul h₁ (Size.plus h (Size.mul h₁ (Size.mul hr ht)) (probe_bound hN hb))

theorem pairs_bound : pairs b ≤ N^25 := by
  have h : 2 ≤ N := by omega
  have ht := traverse_bound hN hb (Nat.pow_le_pow_left hb 3)
  exact Size.plus h (Size.mul (Nat.pow_le_pow_left hb 2) (Size.plus h (visit_bound hN hb) ht))
    (Size.mul (Nat.pow_le_pow_left hb 5) (probe_bound hN hb))

theorem blocks_bound : blocks b ≤ N^14 := by
  have h : 2 ≤ N := by omega
  have h₂ := Nat.pow_le_pow_left hb 2
  have ht := Size.plus h h₂ (Size.one (show 1 ≤ N by omega))
  have hp := Size.plus h (Size.add h (Size.one (show 4 ≤ N by omega)) (Size.one hb))
    (Size.mul (Size.one h) h₂)
  unfold blocks
  rw [pow_two (b^2+1)]
  exact Size.mul (Size.mul (Size.mul ht ht) (Nat.pow_le_pow_left hb 4)) hp

theorem level_bound : level b ≤ N^27 := by
  have h : 2 ≤ N := by omega
  have hp := Size.plus h (pairs_bound hN hb) (visit_bound hN hb)
  have hd := Size.plus h (Nat.pow_le_pow_left hb 2) (Size.one (show 8 ≤ N by omega))
  exact Size.plus h hp (Size.plus h (blocks_bound hN hb) (Size.mul hd (probe_bound hN hb)))

theorem units_bound : units b ≤ N^32 := by
  have h : 2 ≤ N := by omega
  have h₁ := Size.one hb
  have ha := Size.plus h (Size.mul h₁ (traverse_bound hN hb h₁))
    (Size.mul (Size.one (show 8 ≤ N by omega)) (probe_bound hN hb))
  have hp := Size.plus h (probe_bound hN hb) (letters_bound hN hb)
  exact Size.plus h (Size.mul h₁ ha)
    (Size.mul (Nat.pow_le_pow_left hb 2) (Size.plus h (Size.mul h₁ (level_bound hN hb)) hp))

end GI.Tables.Fixed.AtomSearch
