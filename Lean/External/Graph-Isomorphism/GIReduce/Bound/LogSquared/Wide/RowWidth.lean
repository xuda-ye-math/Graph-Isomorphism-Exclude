module

public import GIReduce.Bound.LogSquared.Wide.Rows
public import GIReduce.Bound.Ordinary.Enlarge.Stage

@[expose] public section

/-!
# Sizes at the early diagonal test

All row counts and both input lists are polynomial in the degree
parameter and the input measure. A single fiber depends only on
the degree parameter and the local logarithm.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Linked
namespace Rows
variable (s : F.Stage false) (z : GeneratorCoset (j.cover.group × j.cover.group))

abbrev diagonal := (left s z).diagonal (right s z)

theorem row_count : ((s.source z).layer false).count ≤ Marks.count F false :=
  by simpa only [RowSource.Row,Fintype.card_fin] using
    Fintype.card_le_of_surjective _ (Marks.covers false (s.source z))

def lengthPower := Marks.exponent*8

theorem length (main : GI.CFSG) :
    (diagonal s z).width ≤ ((d+2)*j.measure)^lengthPower := by
  have hl : j.measure ≤ ((d+2)*j.measure)^Marks.exponent :=
    (Nat.le_mul_of_pos_left _ (show 0 < d+2 by omega)).trans
      (Nat.le_self_pow (by unfold Marks.exponent; omega) _)
  have h := j.degree_le_measure.trans hl
  have h2 := Nat.pow_le_pow_left h 2
  have hn := Marks.degree false F main
  rw [lengthPower,pow_mul]
  exact (left s z).diagonal_size (right s z) (j.min_measure.trans hl) h (F.degree_le.trans h)
    ((row_count s z).trans hn) hn ((s.left_length z).trans h2) ((s.right_length z).trans h2)
    ((s.source z).numbered_length.le.trans ((s.source_length z).trans h2))

theorem fiber (main : GI.CFSG) (i : (s.source z).Row false) :
    Nat.card ((diagonal s z).B.fiber i) ≤ (d+2)^Marks.exponent*F.maxLog :=
  (Marks.bounded false (s.source z) main).width i

end Rows
end GI.LogSquared.Wide
end
