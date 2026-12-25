module

public import GIReduce.Bound.Height.Initial.Potential
public import GITheory.Bound.Pass.Degree

@[expose] public section

/-!
# Admissibility at an actual ordinary root

The tree and its labels are unchanged. Any upper bound on the represented
degree that is at least sixteen suffices for the original size.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Bound GI.Tasks

variable {d N : ℕ} {j : Internal d} (F : Frame j) {t : TaskTree}
  (main : CFSG.Factors) (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)

include main estimates

theorem initial_of_degree (hN : 16 ≤ N) (hn : j.degree ≤ N)
    (hv : t.Valid) (hm : t.mass ≤ (F.taskMass : ℝ))
    (hp : t.label.potential ≤ F.taskPotential) : Initial t (HeightScale.expand N) := by
  have h := HeightScale.self_le N
  refine ⟨hv,hN.trans h,hm.trans ?_,hp.trans (F.taskPotential_scaled main estimates hN hn)⟩
  exact_mod_cast F.taskMass_degree.trans (Nat.pow_le_pow_left (hn.trans h) 2)

theorem initial_of_measure (hn : j.measure ≤ N)
    (hv : t.Valid) (hm : t.mass = (F.taskMass : ℝ)) (hl : t.label = F.taskLabel) :
    Initial t (HeightScale.expand N) := by
  apply F.initial_of_degree main estimates (j.min_measure.trans hn) (j.degree_le_measure.trans hn)
    hv hm.le
  rw [hl]
  exact le_rfl

theorem initial_measure (hv : t.Valid) (hm : t.mass = (F.taskMass : ℝ)) (hl : t.label = F.taskLabel) :
    Initial t (HeightScale.expand j.measure) :=
  F.initial_of_measure main estimates le_rfl hv hm hl

end GI.Faithful.Ordinary.Frame
