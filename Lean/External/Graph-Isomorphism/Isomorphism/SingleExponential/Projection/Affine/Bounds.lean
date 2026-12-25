module

public import Isomorphism.SingleExponential.Projection.Linear.Read
public import Isomorphism.SingleExponential.Projection.Walk.Bounds

@[expose] public section

/-!
# Size of the singleton comparison

A compressed homogeneous list is bounded by the square of the paired
degree. This bound applies to the input of both affine procedures,
independently of the size of the elementary group being acted on.
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine

open GI.Faithful GI.Faithful.Layer GI.Tables ShortRead
open GI.SingleExponential.Inflation (capacity enough size_le)

open GI.RAM.QuarticProjection.Inflation (frame_bound)

variable {d i N : ℕ} {t : TopQuestion d} (h : SmallIndex i N t)

include h

theorem coset_bound (a : GeneratorCoset (t.Source × t.Source))
    (hl : 2^a.generators.length ≤ Nat.card (t.Source × t.Source)) :
    (Pullback.coset (Wreath.square t.faithful) a).length ≤ (capacity d i N)^6 := by
  have hC := enough (d := d) i (t.min_measure.trans h.1)
  have h₂ : 2 ≤ capacity d i N := by omega
  have hn := paired_degree h
  let b := a.project (Wreath.square t.faithful)
  let c := Codec.permutation (t.points+t.points)
  have hk : b.generators.length ≤ (capacity d i N)^2 := by
    rw [show b.generators = a.generators.map (Wreath.square t.faithful) from rfl,
      List.length_map]
    apply (short_pair t.pairDomain hl).trans
    rw [two_mul]
    exact Nat.pow_le_pow_left ((Nat.le_succ _).trans hn) _
  have hp : ∀ g, (c.put g).length ≤ (capacity d i N)^2 := Size.permutation hn
  change (c.list.put b.generators ++ c.put b.rep).length ≤ _
  rw [List.length_append]
  exact Size.plus h₂ (Size.list c _ h₂ hk (by decide : 1 ≤ 2) (fun g _ => hp g)) (hp _)

theorem request_bound (B U : Slice t.J) (j : Fin t.q) (a : GeneratorCoset (t.Source × t.Source))
    (hl : 2^a.generators.length ≤ Nat.card (t.Source × t.Source)) :
    (Linear.request N t B U j a).length ≤ (capacity d i N)^10 := by
  have hC := enough (d := d) i (t.min_measure.trans h.1)
  have h₂ : 2 ≤ capacity d i N := by omega
  have hj : j.val+1 ≤ capacity d i N := j.isLt.trans_le
    ((show t.q ≤ t.measure by have := t.degree_le; omega).trans
      (h.1.trans (size_le d i N)))
  have base := frame_bound hC (capped_bound h)
  have lower := frame_bound hC (Size.one (slice_bound h B))
  have upper := frame_bound hC (Size.one (slice_bound h U))
  simp only [Linear.request,List.length_append,Codec.nat_length]
  exact Size.plus h₂ base (Size.plus h₂ lower (Size.plus h₂ upper
    (Size.plus h₂ (Size.one hj) (coset_bound h a hl))))

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine
