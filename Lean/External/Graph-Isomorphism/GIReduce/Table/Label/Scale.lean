module

public import GIReduce.Table.Label.Terminal

@[expose] public section

/-!
# A common scale for label computations

The scale bounds the input packet and the price of an elementary group
operation. Arithmetic below is independent of the choice of polynomial
used to obtain that scale. In particular, the point domain can be
larger than the original packet.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d W : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G}

structure Scale (R : Numbered d s G) (r : Rates) (t : Tables.Input G) (W : ℕ) : Prop where
  packet : t.measure R ≤ W
  operation : t.measure R ^ r.operation ≤ W

namespace Scale

variable (h : Scale R r t W)

include h

theorem lower : 16 ≤ W := (t.min_measure R).trans h.packet

theorem two : 2 ≤ W := le_trans (by decide) h.lower

theorem one : 1 ≤ W := le_trans (by decide) h.lower

theorem degree : s + 1 ≤ W := by
  have he := t.header R
  exact (show s + 1 ≤ t.measure R by omega).trans h.packet

theorem sq : s ^ 2 ≤ W ^ 2 :=
  Nat.pow_le_pow_left ((Nat.le_succ _).trans h.degree) _

theorem gens : s ^ 2 + 1 ≤ W ^ 3 := Size.plus h.two h.sq (Size.one h.one)

theorem raw : 2 * s ^ 2 + 1 ≤ W ^ 4 :=
  Size.plus h.two (Size.mul (Size.one h.two) h.sq) (Size.one h.one)

theorem fee (b : ℕ) : t.measure R ^ (b + r.operation) ≤ W ^ (b + 1) := by
  rw [Nat.pow_add]
  exact Size.mul (Nat.pow_le_pow_left h.packet b) (Size.one h.operation)

end Scale

namespace Point

variable {M K : Subgroup H} (p : Point M K)

structure BoundedBy (d W : ℕ) : Prop where
  size : p.size ≤ W
  subsets : 2 ^ p.clusters ≤ W
  localOrder : ∀ a, d < (p.children a).points.length →
    min (Nat.card (p.children a).action.toPerm.range) (2 ^ (p.children a).points.length) ≤ W

theorem BoundedBy.clusters {p : Point M K} (hp : p.BoundedBy d W) : p.clusters ≤ W :=
  p.layer.parent_count.trans hp.size

variable (h : Scale R r t W) (hp : p.BoundedBy d W)
    (L : Side H I) (B : Side H J)

include h hp in
theorem pad_bound (hl : L.rows.length ≤ W) (hb : B.rows.length ≤ W) :
    p.padUnits L B s * t.measure R ^ r.operation ≤ W ^ 10 := by
  have hs := Size.plus h.two (Size.one hp.size) (Size.one h.one)
  have ht := Size.add h.two (Size.one hl) (Size.one hb)
  have he := Size.mul (Nat.pow_le_pow_left hp.size 2) (Size.plus h.two ht (Size.mul hs h.raw))
  exact Size.mul he (Size.one h.operation)

end Point

end GI.Tables.Label
