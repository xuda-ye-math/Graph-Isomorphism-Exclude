module

public import GIReduce.Bound.Height.Initial.Scale
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Reset

@[expose] public section

/-!
# Polynomial bounds in the original measure for a reset edge

The task tree supplies the mass bound of the current parent.
The top can have any independently bounded presentation. Neither
polynomial is composed with the bound for an earlier reset.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked GI.Tasks

set_option exponentiation.threshold 1024

variable {d a N : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)
    (q : s.Ticket w)

noncomputable def resetPower (a : ℕ) (top : Monomial) :=
  top.plus ⟨sparseExponent a 0,GI.Bound.HeightScale.countPower⟩

noncomputable def resetLength (a : ℕ) (top : Monomial) :=
  (Monomial.mk 0 5).substitute ((resetPower a top).plus ⟨0,1⟩)

variable {tree : TaskTree} {top : Monomial}
    (h : Initial tree (HeightScale.expand N)) (hm : tree.HasMass F.taskMass)
    (ht : F.degree ≤ top.eval (Scales.mk d).P N)

include h hm

theorem parent_mass : F.taskMass ≤ N^(GI.Bound.HeightScale.countPower) := by
  exact_mod_cast h.original_mass _ hm

include ht ord

theorem global_reset : q.job.degree ≤ (resetPower a top).eval (Scales.mk d).P N := by
  apply (s.reset_bound w ord q).trans
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos h.original_min)
  exact Nat.add_le_add ht (Nat.mul_le_mul_left _ (parent_mass h hm))

theorem global_length : q.job.measure ≤ (resetLength a top).eval (Scales.mk d).P N := by
  have hq := s.global_reset w ord q h hm ht
  rw [s.reset_degree w q] at hq
  rw [resetLength,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  apply q.size.trans
  apply Nat.pow_le_pow_left
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos h.original_min)
  exact Nat.add_le_add hq (by simpa [Monomial.eval] using h.original_min)

omit h hm ht in
theorem original_reset {root : Internal d} (R : Frame root)
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hv : tree.Valid) (hmass : tree.mass = R.taskMass) (hl : tree.label = R.taskLabel)
    (hp : tree.HasMass F.taskMass) (hdeg : F.degree ≤ R.degree) :
    q.job.degree ≤ (resetPower a ⟨0,1⟩).eval (Scales.mk d).P root.measure ∧
    q.job.measure ≤ (resetLength a ⟨0,1⟩).eval (Scales.mk d).P root.measure := by
  have h0 := R.initial_measure models estimates hv hmass hl
  have hd : F.degree ≤ (Monomial.mk 0 1).eval (Scales.mk d).P root.measure := by
    simpa only [Monomial.eval,pow_zero,pow_one,one_mul] using
      hdeg.trans (R.degree_le.trans root.degree_le_measure)
  exact ⟨s.global_reset w ord q h0 hp hd,s.global_length w ord q h0 hp hd⟩

end GI.Faithful.Ordinary.Frame.Stage
