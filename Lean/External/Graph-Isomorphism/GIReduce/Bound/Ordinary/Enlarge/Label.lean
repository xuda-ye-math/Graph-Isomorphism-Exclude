module

public import GIReduce.Bound.Ordinary.Frame
public import GITheory.Group.Height.Proper.Potential
public import GITheory.Group.Height.Endpoints
public import GITheory.Bound.Tasks.Path

@[expose] public section

/-!
# Ordinary task labels on the actual local groups

The potential is the largest height plus binary logarithmic mass
among nontrivial factors. A padding value gives zero on empty frames.
Only positive mass gives a child in the task tree.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Tasks

variable {d : ℕ} {j u : Internal d} (F : Frame j) (H : Frame u)

noncomputable def taskMass := ∑ i, mass (F.Part i)

noncomputable def score : Option (Fin F.m) → ℝ
  | none => 0
  | some i => potential (F.Part i)

noncomputable def taskPotential := Finset.univ.sup' Finset.univ_nonempty F.score

noncomputable def taskLabel : Label := ⟨.ordinary,F.taskPotential,0⟩

theorem potential_nonneg : 0 ≤ F.taskPotential :=
  Finset.le_sup' F.score (Finset.mem_univ none)

theorem part_potential (i : Fin F.m) : potential (F.Part i) ≤ F.taskPotential :=
  Finset.le_sup' F.score (Finset.mem_univ (some i))

theorem part_mass (i : Fin F.m) : mass (F.Part i) ≤ F.taskMass :=
  Finset.single_le_sum (f := fun a => mass (F.Part a)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem part_unit (i : Fin F.m) (hi : Nontrivial (F.Part i)) :
    1 ≤ potential (F.Part i) := by
  have hh : (1 : ℝ) ≤ height (F.Part i) := by exact_mod_cast height.positive (F.Part i)
  have hm : (1 : ℝ) ≤ mass (F.Part i) := by exact_mod_cast mass.pos (F.Part i)
  exact hh.trans (le_add_of_nonneg_right (Real.logb_nonneg (by norm_num) hm))

theorem has_part : 0 < F.taskMass ↔ ∃ i, Nontrivial (F.Part i) := by
  constructor
  · intro h
    by_contra hn
    have he : F.taskMass = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have := not_nontrivial_iff_subsingleton.mp (fun hi => hn ⟨i,hi⟩)
      exact mass.zero _
    exact h.ne' he
  rintro ⟨i,hi⟩
  exact (mass.pos _).trans_le (F.part_mass i)

theorem potential_le {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, Nontrivial (F.Part i) → potential (F.Part i) ≤ b) : F.taskPotential ≤ b := by
  apply Finset.sup'_le
  rintro (_ | i) _
  · exact hb
  change potential (F.Part i) ≤ b
  rcases subsingleton_or_nontrivial (F.Part i) with hs | hn
  · simpa only [potential,(height.zero _).mpr hs,mass.zero,Nat.cast_zero,
      Real.logb_zero,zero_add] using hb
  exact h i hn

theorem positive_potential_le {b : ℝ} (hm : 0 < F.taskMass)
    (h : ∀ i, Nontrivial (F.Part i) → potential (F.Part i) ≤ b) : F.taskPotential ≤ b := by
  obtain ⟨i,hi⟩ := F.has_part.mp hm
  exact F.potential_le ((zero_le_one.trans (F.part_unit i hi)).trans (h i hi)) h

theorem task_step (hm : 0 < H.taskMass)
    (h : ∀ i, Nontrivial (H.Part i) → potential (H.Part i) + 1/2^15 ≤ F.taskPotential) :
    Label.Step H.taskLabel F.taskLabel :=
  ⟨H.potential_nonneg,show H.taskPotential + 1/2^15 ≤ F.taskPotential from
    le_sub_iff_add_le.mp (H.positive_potential_le hm fun i hi => le_sub_iff_add_le.mpr (h i hi))⟩

theorem task_rank (hm : 0 < H.taskMass)
    (h : ∀ i, Nontrivial (H.Part i) → potential (H.Part i) + 1/2^15 ≤ F.taskPotential) :
    H.taskLabel.rank < F.taskLabel.rank :=
  Label.next_rank (x := F.taskLabel) (by intro he; cases he) (.first (F.task_step H hm h))

end GI.Faithful.Ordinary.Frame
