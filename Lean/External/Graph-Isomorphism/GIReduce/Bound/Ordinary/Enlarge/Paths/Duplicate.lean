module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Enlarge.Paths.Edge

@[expose] public section

/-!
# Projected requests issued on a duplicated frame

The temporary duplicate contributes a factor of two to mass and
degree, but does not consume a separate recursive edge. The strict
drop may be verified relative to its potential or directly relative
to the original ordinary job.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Height GI.Tasks GI.Bound

variable {d a : ℕ} {j u : Internal d} (F : Frame j) (H : Frame u)


variable (z : GeneratorCoset F.Fiber) {b : Bool} (s : (F.originalFrame z).Stage b)
  (w : GeneratorCoset ((F.originalPair z).cover.group × (F.originalPair z).cover.group))
  (ord : ExceptionalOrder.{0} d a) (hd : 5 ≤ d)
  (q : s.Child w hd) (models : GI.CFSG.Factors)

include ord in
theorem copy_reset_bound :
    q.val.job.degree ≤ F.degree + 2*((Scales.mk d).P ^ sparseExponent a 0 * F.taskMass) := by
  apply (s.reset_bound w ord q.val).trans
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_left _ (F.original_mass_le z)).trans_eq (mul_left_comm _ _ _)

include ord models

theorem copy_row_edge (h : Label.Step q.val.frame.taskLabel F.taskLabel) :
    F.OrdinaryEdge q.val.frame a where
  exact _ := q.val.exact_frame
  compact := q.val.compact
  top := (s.child_controls w q.val).1.trans (F.paired_top _ F.bundled_start z).le
  degree := (s.retains_top w q.val).le
  localOrder := (s.child_controls w q.val).2.trans (F.paired_maxLog _ F.bundled_start z)
  positive := s.child_positive w hd q
  step := h
  mass := by
    have ht := (s.source w).ticket_classified models b (s.contains w) q.val
    have hm := ((F.originalFrame z).active_mass b).trans (F.original_mass_le z)
    apply ht.trans
    apply (Nat.mul_le_mul_left _ hm).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  domain := Or.inr (F.copy_reset_bound z s w ord hd q)

theorem copy_local_edge (h : Label.Step q.val.frame.taskLabel (F.originalFrame z).taskLabel) :
    F.OrdinaryEdge q.val.frame a := by
  refine F.copy_row_edge z s w ord hd q models ⟨h.1,?_⟩
  have h0 : q.val.frame.taskPotential + 1/2^15 ≤ (F.originalFrame z).taskPotential := h.2
  exact h0.trans (F.original_potential z)

end GI.Faithful.Ordinary.Frame
