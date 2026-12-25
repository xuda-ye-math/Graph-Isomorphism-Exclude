module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Interface

@[expose] public section

/-!
# Lengths of the actual layer packets

The paired result uses a single permutation on a disjoint sum. The
bound therefore also accounts for the renumbering of the two rows.
-/

namespace GI.RAM.QuarticProjection.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables ShortRead.Second
open GI.Quartic.Inflation (capacity enough ordinary_le size_le)

variable {d i N : ℕ} {t : TopQuestion d} (hd : 5 ≤ d) (h : BeyondPowers i N t)
    (B U : Slice t.J) (z : t.AtSlice U)

theorem frame_bound {C a : ℕ} {w : Bits} (hC : 16 ≤ C) (hw : w.length ≤ C^a) :
    (Driver.frame w).length ≤ C^(a+1) := by
  have hp : 1 ≤ C^a := Nat.one_le_pow _ _ (by omega)
  rw [Driver.frame_length,pow_succ]
  calc
    _ ≤ C^a*3 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

include hd h

theorem capped_bound : (capped N t).length ≤ (capacity d i N)^2 := by
  have ht := h.1.1.1.1
  have hn := size_le d i N
  have hl := enough (d := d) i (t.min_measure.trans ht)
  have hp : projectedCap d N ≤ capacity d i N :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 26 ≠ 0) N)).trans (ordinary_le hd i N)
  have he : t.packet.encode.length ≤ N := (Nat.le_add_left _ _).trans ht
  rw [capped,project,List.length_append,List.length_append,Codec.nat_length,Codec.nat_length,pow_two]
  exact (show _ ≤ 4 * capacity d i N by omega).trans (Nat.mul_le_mul_right _ (by omega))

theorem slice_bound : (slice B).length ≤ capacity d i N :=
  (normal_bits t h.1.1.1.1 B).1.trans (ordinary_le hd i N)

theorem paired_degree : t.points + t.points + 1 ≤ capacity d i N := by
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hh := Size.plus h₂ (Size.add h₂ t.points_bound t.points_bound)
    (Size.one (by omega : 1 ≤ t.measure))
  exact (Layer.grow t h.1.1.1.1 hh (by decide : 4 ≤ 26*1)).trans
    (by rw [pow_one]; exact ordinary_le hd i N)

theorem pair_bound (hz : ShortAt z) :
    (Cyclic.pairs t z.data).length ≤ (capacity d i N)^10 := by
  have hC := enough (d := d) i (t.min_measure.trans h.1.1.1.1)
  have h₂ : 2 ≤ capacity d i N := by omega
  have h₁ := Size.one (show 1 ≤ capacity d i N by omega)
  unfold Cyclic.pairs ShortRead.Pullback.reply
  cases he : z.data.answer with
  | none => exact Size.up h₂ h₁ (by decide)
  | some x =>
    let a := x.project (Wreath.square t.faithful)
    let c := Codec.permutation (t.points+t.points)
    have hl : a.generators.length ≤ (capacity d i N)^5 := by
      rw [show a.generators = x.generators.map (Wreath.square t.faithful) from rfl,List.length_map]
      exact (Layer.grow t h.1.1.1.1 (hz x he) (by decide : 108 ≤ 26*5)).trans
        (Nat.pow_le_pow_left (ordinary_le hd i N) _)
    have hp : ∀ p, (c.put p).length ≤ (capacity d i N)^2 :=
      Size.permutation (paired_degree hd h)
    change (true :: (c.list.put a.generators ++ c.put a.rep)).length ≤ _
    rw [List.length_cons,List.length_append]
    exact Size.plus h₂ (Size.plus h₂ (Size.list c _ h₂ hl (by decide : 1 ≤ 2)
      (fun p _ => hp p)) (hp _)) h₁

theorem payload_bound (hz : ShortAt z) :
    (payload N t B U z).length ≤ (capacity d i N)^12 := by
  have hC := enough (d := d) i (t.min_measure.trans h.1.1.1.1)
  have h₂ : 2 ≤ capacity d i N := by omega
  have a := frame_bound hC (capped_bound hd h)
  have b := frame_bound hC (Size.one (slice_bound hd h B))
  have c := frame_bound hC (Size.one (slice_bound hd h U))
  simp only [payload,List.length_append,← Nat.add_assoc]
  exact Size.up h₂ (Size.plus h₂ (Size.plus h₂ (Size.plus h₂ a b) c) (pair_bound hd h U z hz))
    (by decide)

theorem initial_bound : (initial N t B).length ≤ (capacity d i N)^4 := by
  have hC := enough (d := d) i (t.min_measure.trans h.1.1.1.1)
  rw [initial,List.length_append]
  exact Size.plus (by omega) (frame_bound hC (capped_bound hd h)) (Size.one (slice_bound hd h B))

end GI.RAM.QuarticProjection.Inflation
