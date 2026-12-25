module

public import GIReduce.Bound.Ordinary.Enlarge.Width
public import GIReduce.Bound.Ordinary.Enlarge.Children
public import GIReduce.Bound.Height.Align.Stage

@[expose] public section

/-!
# Parameters of the common-top dialogue on a structural layer

Both widths refer directly to the original measure. The ambient
source is computed from the current correlated answer. No accuracy
or length hypothesis on the latter is needed for these estimates.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

noncomputable abbrev diagonal := (s.left w).diagonal (s.right w)

abbrev Ticket := (s.left w).Ticket (s.right w)

noncomputable def offsetAction : Perm (F.markCount b) :=
  ((s.source w).projection b).points (s.offset w).val

def degreePower (a : ℕ) : Monomial := ⟨sparseExponent a 0,sparseExponent a 0⟩

def inputPower (a : ℕ) : Monomial := (Monomial.mk 0 8).substitute (degreePower a)

theorem degree_eval (a D N : ℕ) :
    (degreePower a).eval D N = (D*N)^sparseExponent a 0 := (mul_pow _ _ _).symm

theorem row_count : ((s.source w).layer b).count ≤ F.markCount b :=
  by simpa only [RowSource.Row,Fintype.card_fin] using
    Fintype.card_le_of_surjective _ ((s.source w).covers b)

theorem measure_le (a : ℕ) : j.measure ≤ (degreePower a).eval (Scales.mk d).P j.measure := by
  rw [degree_eval]
  exact (Nat.le_mul_of_pos_left _ (Scales.mk d).P_pos).trans
    (Nat.le_self_pow (by unfold sparseExponent; omega) _)

include ord in
theorem mark_le : F.markCount b ≤ (degreePower a).eval (Scales.mk d).P j.measure := by
  rw [degree_eval]
  exact F.mark_measure b ord

include ord in
theorem width : (s.diagonal w).width ≤ (inputPower a).eval (Scales.mk d).P j.measure := by
  have hl := measure_le (j := j) a
  have h := j.degree_le_measure.trans hl
  have h2 := Nat.pow_le_pow_left h 2
  have hn := mark_le (F := F) (b := b) ord
  rw [inputPower,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (s.left w).diagonal_size (s.right w) (j.min_measure.trans hl) h (F.degree_le.trans h)
    ((s.row_count w).trans hn) hn ((s.left_length w).trans h2) ((s.right_length w).trans h2)
    ((s.source w).numbered_length.le.trans ((s.source_length w).trans h2))

noncomputable def maxRow (F : Frame j) (a : ℕ) := (Scales.mk d).P ^ sparseExponent a 0 * F.maxLog

include ord in
theorem row_size (i : (s.source w).Row b) :
    Nat.card ((s.diagonal w).B.fiber i) ≤ maxRow F a :=
  ((s.source w).display_bounded b ord).width i

end GI.Faithful.Ordinary.Frame.Stage
