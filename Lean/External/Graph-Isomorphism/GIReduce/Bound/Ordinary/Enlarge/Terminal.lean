module

public import GIReduce.Bound.Ordinary.Enlarge.Label
public import GIReduce.Bound.Ordinary.Linear.Hard

@[expose] public section

/-!
# The zero-mass exit already belongs to the linear prefix

Zero task mass is equivalent to equality of the denominator and
the top kernel. In that case the first route has reached its goal
even before any extension, so this input cannot be blocked.
-/

namespace GI.Faithful.Ordinary.Frame

variable {d : ℕ} {j : Internal d} (F : Frame j)

theorem mass_zero : F.taskMass = 0 ↔ F.kernel = j.cover.denominator := by
  rw [← Nat.le_zero,← Nat.not_lt,F.has_part]
  constructor
  · intro h
    apply le_antisymm _ F.full
    intro g hg
    rw [← j.cover.ker_project,MonoidHom.mem_ker]
    apply (F.separate ⟨g,hg⟩).mp
    intro i
    have hi : Subsingleton (F.Part i) := not_nontrivial_iff_subsingleton.mp
      (fun hnt => h ⟨i,hnt⟩)
    exact congrArg Subtype.val (hi.elim ((F.factor i).rangeRestrict ⟨g,hg⟩) 1)
  rintro he ⟨i,hi⟩
  apply not_subsingleton (F.Part i)
  have hz (y : F.Part i) : y = 1 := by
    obtain ⟨_,g,rfl⟩ := y
    apply Subtype.ext
    apply (F.separate g).mpr _ i
    rw [← MonoidHom.mem_ker,j.cover.ker_project]
    exact he.le g.property
  exact ⟨fun y w => (hz y).trans (hz w).symm⟩

theorem mass_positive : 0 < F.taskMass ↔ j.cover.denominator < F.kernel := by
  rw [Nat.pos_iff_ne_zero,ne_eq,F.mass_zero]
  exact ⟨fun h => lt_of_le_of_ne F.full (Ne.symm h),fun h => h.ne'⟩

theorem reached_of_zero (hd : 5 ≤ d) (h : F.taskMass = 0) : F.Reached hd := by
  exact le_antisymm (F.route hd).contained ((F.mass_zero.mp h).le.trans (F.route hd).ascending)

theorem hard_positive {hd : 5 ≤ d} {c : Rules} (h : F.Hard hd c) : 0 < F.taskMass :=
  Nat.pos_of_ne_zero (fun he => h.unfinished (F.reached_of_zero hd he))

theorem edge {u : Internal d} (H : Frame u) (hd : 5 ≤ d)
    (h : 0 < H.taskMass → Tasks.Label.Step H.taskLabel F.taskLabel) :
    (H.taskMass = 0 ∧ H.Reached hd) ∨ (0 < H.taskMass ∧
      H.taskPotential + 1/2^15 ≤ F.taskPotential ∧ H.taskLabel.rank < F.taskLabel.rank) := by
  rcases Nat.eq_zero_or_pos H.taskMass with hz | hp
  · exact Or.inl ⟨hz,H.reached_of_zero hd hz⟩
  exact Or.inr ⟨hp,(h hp).2,Tasks.Label.next_rank (x := F.taskLabel)
    (by intro he; cases he) (.first (h hp))⟩

end GI.Faithful.Ordinary.Frame
