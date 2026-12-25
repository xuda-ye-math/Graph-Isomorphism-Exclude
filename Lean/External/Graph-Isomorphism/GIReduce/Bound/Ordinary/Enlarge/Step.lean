module

public import GIReduce.Bound.Ordinary.Enlarge.Potential
public import GIReduce.Bound.Ordinary.Enlarge.Label

@[expose] public section

/-!
# Restoration as one ordinary child

The cost accounting applies to the frame of the actual shrunk
intersection. It works for every supplied coset, so validity of
previous replies is not needed for the decrease.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

open GI.Height GI.Tasks GI.Faithful.Ordinary

variable [Finite G] {j : Internal d} (F : Frame j) (z : GeneratorCoset x.grouped.P.hull)

theorem frame_step
    (h : ∀ i, x.Minimal i → Nontrivial (x.Source i) → x.Affordable (F.taskPotential-1/512) i)
    (hm : 0 < (x.grouped.frame z).taskMass) :
    Label.Step (x.grouped.frame z).taskLabel F.taskLabel :=
  F.task_step _ hm (x.frame_drop z _ h)

theorem frame_rank
    (h : ∀ i, x.Minimal i → Nontrivial (x.Source i) → x.Affordable (F.taskPotential-1/512) i)
    (hm : 0 < (x.grouped.frame z).taskMass) :
    (x.grouped.frame z).taskLabel.rank < F.taskLabel.rank :=
  F.task_rank _ hm (x.frame_drop z _ h)

theorem frame_cost {c : ℕ} (h : ∑ i, mass (x.Source i) ≤ c * F.taskMass) :
    (x.grouped.frame z).taskMass ≤ c * F.taskMass :=
  (x.frame_mass z).trans h

end GI.Faithful.Linked.Presented
