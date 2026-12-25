module

public import GIReduce.Bound.Ordinary.Matching.Sides
public import GIReduce.Bound.Ordinary.Matching.Limits
public import GIReduce.Bound.Ordinary.Perfect.Price

@[expose] public section

/-!
# A coordinate action for wide perfect layers

Its square is used only as the row set of a compatible table.
The size bound is polynomial in the full packet and P. It does
not require a small multiplicity or a small original degree.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables GI.Faithful.Inflated

def spread := 13*108

def extent (a : ℕ) : Monomial :=
  (Monomial.mk 0 spread).plus ((Perfect.dimension a).product (Perfect.dimension a))

variable {d a : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} (w : PerfectStep B U) (ord : ExceptionalOrder.{0} d a)

abbrev dimension :=
  let D := (w.recover hd ord).1
  (j.single hd).q + (j.single hd).q * D.n

def representation : (j.single hd).Source →* Perm (dimension w ord) :=
  let D := (w.recover hd ord).1
  (Perfect.numbered (j.single hd) D).action.comp (image (j.single hd) D)

theorem representation_iff {g h : (j.single hd).Source}
    (he : (j.single hd).quotient U g = (j.single hd).quotient U h) :
    representation w ord g = representation w ord h ↔
    (j.single hd).quotient B g = (j.single hd).quotient B h :=
  (Perfect.numbered (j.single hd) (w.recover hd ord).1).injective.eq_iff.trans
    (image_iff _ _ he)

theorem dimension_le :
    dimension w ord + dimension w ord + 2 ≤ (Perfect.dimension a).eval (Scales.mk d).P j.measure :=
  Perfect.degree_packet hd w ord ⟨[],1⟩

private theorem magnify (j : Internal d) (hd : 5 ≤ d) :
    (j.single hd).measure^108 ≤ j.measure^spread := by
  rw [spread,pow_mul j.measure]
  exact Nat.pow_le_pow_left (j.single_size hd) _

theorem extent_le :
    (j.single hd).measure^108 +
        (Perfect.dimension a).eval (Scales.mk d).P j.measure *
        (Perfect.dimension a).eval (Scales.mk d).P j.measure ≤
      (extent a).eval (Scales.mk d).P j.measure := by
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  exact Nat.add_le_add (magnify j hd) le_rfl

theorem grid_bound :
    dimension w ord * dimension w ord + 1 ≤ (extent a).eval (Scales.mk d).P j.measure := by
  have hh := dimension_le w ord
  have ht : 1 ≤ (j.single hd).measure^108 :=
    Nat.one_le_pow _ _ ((by decide : 1 ≤ 16).trans (j.single hd).min_measure)
  rw [Nat.add_comm]
  exact (Nat.add_le_add ht (Nat.mul_le_mul (by omega) (by omega))).trans (extent_le (hd := hd))

theorem packet_extent (j : Internal d) (hd : 5 ≤ d) :
    (j.single hd).measure^108 ≤ (extent a).eval (Scales.mk d).P j.measure :=
  (Nat.le_add_right _ _).trans (extent_le (hd := hd))

theorem points_extent (j : Internal d) (hd : 5 ≤ d) :
    (j.single hd).points + (j.single hd).points + 1 ≤
      (extent a).eval (Scales.mk d).P j.measure := by
  let t := j.single hd
  have hm := (by decide : 2 ≤ 16).trans t.min_measure
  apply le_trans _ (packet_extent j hd)
  have hp := Size.plus hm (Size.add hm t.points_bound t.points_bound) (Size.one
    (show 1 ≤ t.measure by omega))
  exact hp.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem frame_extent (F : Frame j) :
    F.m+1 ≤ (extent a).eval (Scales.mk d).P j.measure := by
  have hs := F.count
  have hm := j.degree_le_measure
  have ht := j.min_measure
  have h₁ : j.measure+2 ≤ j.measure^spread := by
    have g : j.measure+2 ≤ j.measure^2 := Size.add ((by decide : 2 ≤ 16).trans ht)
      (Size.one le_rfl) (Size.one ((by decide : 2 ≤ 16).trans ht))
    apply g.trans
    exact Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ spread)
  apply le_trans (show F.m+1 ≤ j.measure+2 by omega)
  apply h₁.trans
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans ht))
  rw [Monomial.eval,pow_zero,one_mul]
  exact Nat.le_add_right _ _

theorem comparison_width (F : Frame j)
    (x : GeneratorCoset ((j.single hd).Source × (j.single hd).Source))
    (hx : x.generators.length ≤ (j.single hd).measure^108) :
    (check F hd (representation w ord) x).width ≤ (extent a).eval (Scales.mk d).P j.measure := by
  have h : 16 ≤ (j.single hd).measure^108 :=
    (j.single hd).min_measure.trans (Nat.le_self_pow (by decide) _)
  exact Problem.width_le _ (h.trans (packet_extent j hd)) (points_extent j hd)
    (frame_extent F) (grid_bound w ord) (hx.trans (packet_extent j hd))

end GI.Faithful.Ordinary.Matching
