module

public import GIReduce.Bound.Layers.Encoding
public import GIReduce.Table.Fixed.Estimates.Search.Units

@[expose] public section

/-!
# The packet scale for the layer traversal

Write C = F N^26 for the terminal listing threshold. The actual bit
strings of the normal and commutator lists, layer representatives and
paired cosets fit the C^16 packet used by the local operations. A subset
search uses at most 2^q stages. It does not materialize all subsets of
the q times the layer size positions.
-/

namespace GI.Faithful.Layer

open GI.Tables

def allowance (d N : ℕ) := projectedCap d (N^26)

variable {d N : ℕ} (t : TopQuestion d) (h : t.measure ≤ N)

include h

theorem base : t.measure ^ 26 ≤ allowance d N :=
  (Nat.pow_le_pow_left h _).trans (Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos)

theorem grow {x k e : ℕ} (hx : x ≤ t.measure ^ k) (he : k ≤ 26*e) :
    x ≤ (allowance d N)^e := by
  apply le_trans _ (Nat.pow_le_pow_left (base t h) e)
  rw [← pow_mul]
  exact Size.up ((by decide : 2 ≤ 16).trans t.min_measure) hx he

theorem large : t.measure ≤ allowance d N :=
  (Nat.le_self_pow (by decide) _).trans (base t h)

theorem min : 16 ≤ allowance d N := t.min_measure.trans (large t h)

theorem pair_bits (p : GeneratorCoset (t.Source × t.Source))
    (hp : p.generators.length ≤ t.measure ^ 108) :
    (t.pairBits p).length ≤ (allowance d N)^5 :=
  grow t h (t.pair_length p hp) (by decide)

theorem normal_bits (B : Slice t.J) :
    B.generatorBits.length ≤ allowance d N ∧ B.commutatorBits.length ≤ allowance d N := by
  have hd := t.degree_le
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hs : t.J.degree + 1 ≤ t.measure := by omega
  exact ⟨(Size.up h₂ (B.generators_size h₂ hs) (by decide)).trans (base t h),
    (Size.up h₂ (B.commutators_size h₂ hs) (by decide)).trans (base t h)⟩

theorem row_bits (B U : Slice t.J) (hu : B.group ≤ U.group)
    (hw : B.width U ≤ allowance d N) :
    (B.encoded U hu).length ≤ (allowance d N)^4 := by
  have hd := t.degree_le.trans (large t h)
  have hn := min t h
  exact B.bits U hu (by omega) (by omega) hw

theorem point_count (B U : Slice t.J) (hu : B.group ≤ U.group)
    (hw : B.width U ≤ allowance d N) :
    (domain (t.quotient B) (B.passage U hu) t.faithful t.faithful_injective
      (B.listing U hu)).points.length ≤ (allowance d N)^3 := by
  have hd := t.degree_le.trans (large t h)
  have hn := min t h
  have hp := t.points_bound.trans
    ((Nat.pow_le_pow_right (Nat.zero_lt_of_lt (by have := t.min_measure; omega : 1 < t.measure))
      (by decide)).trans (base t h))
  rw [TopQuestion.AtSlice.step_points]
  exact Size.add (by omega) (Size.add (by omega) (Size.one hp) (Size.one hp))
    (Size.mul (Size.one (by omega : t.q ≤ allowance d N)) (Size.one hw))

theorem stages_count : 2^t.q ≤ allowance d N := by
  have hh := t.min_measure.trans h
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) t.short).trans
    ((Scales.mk d).W_le_F.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))

theorem atom_units : Fixed.AtomSearch.units t.J.degree ≤ (allowance d N)^2 := by
  have hd := t.degree_le
  exact grow t h (Fixed.AtomSearch.units_bound t.min_measure (by omega)) (by decide)

end GI.Faithful.Layer
