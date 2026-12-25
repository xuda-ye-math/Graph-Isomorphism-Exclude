module

public import GIReduce.Bound.Intersection.Dimensions

@[expose] public section

/-!
# Local G1 calls around a diagonal test

The reserve counts subgroup membership, kernel and preimage operations.
An extra polynomial factor is available per operation. Turning such a
charge into program steps requires the corresponding implementation bounds.
-/

namespace GI.Faithful.Short

variable {d : ℕ} (r : Short d)

def Good (a : r.Reply) : Prop :=
  r.Exact a ∧ ∀ b, a = some b → b.generators.length ≤ r.measure ^ 8

theorem reject_good (hz : r.topQuestion.Good none) : r.Good none :=
  ⟨r.reject hz.1, fun _ e => by contradiction⟩

theorem restore_good (z : GeneratorCoset r.Top) (hz : r.topQuestion.Good (some z))
    (ans : (r.diagonalInput r.computed z).Reply)
    (ha : (r.diagonalInput r.computed z).Good ans) :
    r.Good (r.restore r.computed z ans) :=
  ⟨r.restore_exact _ _ hz.1 _ ha, restore_length hz ans ha⟩

/-- One membership test per entry of each of the three input lists. -/
def compressions (z : GeneratorCoset r.Top) : ℕ :=
  r.square.gens.length +
    ((r.paired r.computed z).project (r.second.prodMap r.second)).generators.length +
    (Paired.diagonalCoset r.localGens).generators.length

theorem compressions_eq (z : GeneratorCoset r.Top) :
    r.compressions z = 3 * r.localGens.length + (r.paired r.computed z).generators.length := by
  simp only [compressions, square, productGenerators, GeneratorCoset.project,
    Paired.diagonalCoset, List.length_append, List.length_map]
  omega

/-- Three kernels, two lifts per entry of the projected answer, and two
inverse images per entry of the compressed reply, including representatives.
Reading and projecting the incoming packet gets its own linear reserve. -/
def units (a : r.topQuestion.Reply) : ℕ :=
  match a with
  | none => r.measure
  | some z => r.measure + 3 + 2 * (z.generators.length + 1) + r.compressions z +
      2 * (r.squareDegree ^ 2 + 1)

theorem units_le (a : r.topQuestion.Reply) (ha : r.topQuestion.Good a) :
    r.units a ≤ r.measure ^ 8 := by
  cases a with
  | none => exact Nat.le_self_pow (by decide) _
  | some z =>
    have hn := r.min_measure
    have h (k : ℕ) (hk : k ≤ 7) := Nat.pow_le_pow_right (by omega : 0 < r.measure) hk
    have hz : z.generators.length ≤ r.measure ^ 7 := le_trans (top_length ha) (h 4 (by decide))
    have ht := le_trans r.local_length (h 2 (by decide))
    have hp := paired_length ha
    have hs : r.squareDegree ^ 2 ≤ r.measure ^ 7 := by
      apply le_trans _ (h (3 * 2) (by decide))
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (le_trans (Nat.le_add_right _ _) r.square_le) _
    have hu := Nat.le_self_pow (by decide : 7 ≠ 0) r.measure
    have hv := Nat.mul_le_mul_left (r.measure ^ 7) hn
    rw [units, r.compressions_eq z, Nat.pow_succ r.measure 7]
    omega

/-- The caller may increase the per-operation exponent without changing
the number, degree or contents of any recursive request. -/
def fee (e : ℕ) (a : r.topQuestion.Reply) : ℕ := r.units a * r.measure ^ e

theorem fee_le {N : ℕ} (hN : r.measure ≤ N) (e : ℕ) (a : r.topQuestion.Reply)
    (ha : r.topQuestion.Good a) : r.fee e a ≤ N ^ (8 + e) := by
  apply le_trans _ (Nat.pow_le_pow_left hN _)
  rw [fee, Nat.pow_add]
  exact Nat.mul_le_mul_right _ (r.units_le a ha)

end GI.Faithful.Short
