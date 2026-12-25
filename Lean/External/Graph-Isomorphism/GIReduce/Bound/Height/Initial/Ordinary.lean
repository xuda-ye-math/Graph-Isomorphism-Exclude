module

public import GIReduce.Bound.Height.Initial.CurrentTop

@[expose] public section

/-!
# Polynomial bounds for ordinary frames

The rank and path estimates are available before tree construction. Once a
valid tree starts at this frame its counts and all reachable local degrees
are bounded directly by the original input measure.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Tasks GI.Bound

set_option exponentiation.threshold 1024

variable {d N : ℕ} {j : Internal d} (F : Frame j)
  (main : CFSG.Factors) (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)

include main estimates

theorem taskLabel_rank_of_degree (hN : 16 ≤ N) (hn : j.degree ≤ N) :
    F.taskLabel.rank + 1 ≤ HeightScale.rankPower * Nat.log 2 N :=
  Label.original_rank (le_trans (by decide) hN)
    (Label.initial_rank (hN.trans (HeightScale.self_le _)) (F.taskPotential_scaled main estimates hN hn))

theorem taskLabel_rank : F.taskLabel.rank + 1 ≤ HeightScale.rankPower * Nat.log 2 j.measure :=
  F.taskLabel_rank_of_degree main estimates j.min_measure j.degree_le_measure

theorem taskLabel_path {n : ℕ} (hp : Label.Path F.taskLabel n) :
    n ≤ HeightScale.rankPower * Nat.log 2 j.measure :=
  (Label.path_bound hp).trans (F.taskLabel_rank main estimates)

variable {t : TaskTree}

theorem count_measure (hv : t.Valid) (hm : t.mass = (F.taskMass : ℝ)) (hl : t.label = F.taskLabel) :
    t.nodes ≤ j.measure ^ (HeightScale.countPower) ∧ t.charge ≤ (j.measure : ℝ) ^ (HeightScale.countPower) ∧
      ∀ m, t.HasMass m → m ≤ (j.measure : ℝ) ^ (HeightScale.countPower) :=
  (F.initial_measure main estimates hv hm hl).original_count

theorem local_degree_measure (hv : t.Valid) (hm : t.mass = (F.taskMass : ℝ)) (hl : t.label = F.taskLabel)
    {x y : Record} {W : ℕ} (hr : Record.Reaches t W x y) :
    y.parts.sum ≤ W * j.measure ^ (HeightScale.degreePower) :=
  (F.initial_measure main estimates hv hm hl).original_local_degree hr

end GI.Faithful.Ordinary.Frame
