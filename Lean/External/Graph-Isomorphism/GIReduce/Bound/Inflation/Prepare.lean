module

public import GIReduce.Bound.Inflation.Capacity

@[expose] public section

/-!
# Preparation of the simultaneous factor coordinates

The extent uses the clamped order when the factor is numbered
and the degree d for the natural-letter comparisons. The cover
degree controls the paired lists and the simple-element search.
-/

namespace GI.Faithful.Inflated

open GI.Faithful.Layer GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Recognition GI.Simple

variable {d k a N : ℕ} {t : TopQuestion d}
    {B U : Slice t.J} (w : PerfectStep B U) (v : w.context.Seed)

def extent (a : ℕ) :=
  ((t.J.degree^2*t.J.degree^2 + 3*t.J.degree^2) + 1) +
    (min v.order ((Scales.mk d).P ^ sparseExponent a 0) + (d+1)^6)

theorem pair_extent (a : ℕ) (i : v.Index) :
    (v.copies.swapped i).length ≤ extent w v a :=
  (v.pair_length i).trans ((Nat.le_succ _).trans (Nat.le_add_right _ _))

theorem listing_extent (hs : v.order ≤ (Scales.mk d).P ^ sparseExponent a 0) :
    v.order ≤ extent w v a := by
  rw [extent,min_eq_left hs]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)

theorem triples_extent {T : Type} [Group T] [DecidableEq T] (a : ℕ) (z : Sample T d) :
    z.pairs.length * (z.triples.length * z.triples.length) ≤ (extent w v a)^2 := by
  have hf : d ^ 6 ≤ extent w v a :=
    (Nat.pow_le_pow_left (Nat.le_succ d) 6).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  rw [sq]
  exact Nat.mul_le_mul (z.pair_bound.trans hf) ((Nat.mul_le_mul z.length z.length).trans
    (by rw [← Nat.pow_add]; exact hf))

theorem extent_bound (h : t.measure ≤ N) : extent w v a ≤ (capacity d k a N)^8 := by
  have he : 16 ≤ capacity d k a N := enough h
  have h₂ : 2 ≤ capacity d k a N := by omega
  have hs := (Nat.le_succ _).trans (degree_packet (k := k) (a := a) h)
  have hu := Nat.pow_le_pow_left hs 2
  have hv := Size.plus h₂ (Size.mul hu hu) (Size.mul (Size.one (by omega : 3 ≤ capacity d k a N)) hu)
  have hd := (Nat.le_succ _).trans (degree_le d k a N)
  exact Size.plus h₂ (Size.plus h₂ hv (Size.one (by omega : 1 ≤ capacity d k a N)))
    (Size.plus h₂ (Size.one ((min_le_right _ _).trans (threshold_le d k a N)))
      (Nat.pow_le_pow_left hd 6))

def preparation (a : ℕ) :=
  AtomSearch.units t.J.degree + (extent w w.context.seed a)^12

theorem preparation_bound (h : t.measure ≤ N) : preparation w a ≤ (capacity d k a N)^97 := by
  have h₂ : 2 ≤ capacity d k a N := (by decide : 2 ≤ 16).trans (enough h)
  have hu := (Layer.atom_units t h).trans (Nat.pow_le_pow_left (base_le d k a N) _)
  have hv := Nat.pow_le_pow_left (extent_bound (k := k) (a := a) w w.context.seed h) 12
  rw [← pow_mul] at hv
  exact Size.plus h₂ hu hv

end GI.Faithful.Inflated
