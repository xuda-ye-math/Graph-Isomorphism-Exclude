module

public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Cost
public import GIReduce.Bound.Height.Initial.Ordinary

@[expose] public section

/-!
# The cost of resetting the local permutation domains

Each active simple coordinate has mass at least one. Thus the
new local domain is bounded by a single parameter power times
the parent mass. The top degree is retained exactly. This avoids
iterating the polynomial bound on the previous packet length.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Height

variable {d a : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

theorem position_mass : F.positionCount b ≤ F.activeMass b := by
  rw [F.positionCount_eq,Nat.card_eq_fintype_card,← Finset.card_univ,activeMass]
  simpa only [Finset.sum_const,smul_eq_mul,mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (f := fun _ : F.Active b => 1)
      (g := fun i => mass (F.Atom i.val)) (fun i _ => mass.pos (F.Atom i.val))

theorem marks_mass (ord : ExceptionalOrder.{0} d a) :
    F.markCount b ≤ (Scales.mk d).P ^ sparseExponent a 0 * F.activeMass b :=
  (F.mark_bound b ord).trans (Nat.mul_le_mul_left _ (F.position_mass b))

theorem combined_marks (ord : ExceptionalOrder.{0} d a) :
    F.markCount false + F.markCount true ≤ (Scales.mk d).P ^ sparseExponent a 0 * F.taskMass := by
  apply (Nat.add_le_add (F.marks_mass false ord) (F.marks_mass true ord)).trans
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ F.both_mass

end GI.Faithful.Ordinary.Frame

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

variable (q : s.Ticket w)

theorem reset_degree : q.job.degree = F.degree + F.markCount b := by
  cases q <;> rfl

theorem retains_top : q.frame.degree = F.degree := by
  cases q <;> rfl

include ord in
theorem reset_bound :
    q.job.degree ≤ F.degree + (Scales.mk d).P ^ sparseExponent a 0 * F.taskMass := by
  rw [s.reset_degree w q]
  exact Nat.add_le_add_left ((F.marks_mass b ord).trans
    (Nat.mul_le_mul_left _ (F.active_mass b))) _

include ord in
theorem reset_measure : q.job.measure ≤
    (F.degree + (Scales.mk d).P ^ sparseExponent a 0 * F.taskMass + 2)^5 := by
  have h := s.reset_bound w ord q
  rw [s.reset_degree w q] at h
  exact q.size.trans (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

end GI.Faithful.Ordinary.Frame.Stage
