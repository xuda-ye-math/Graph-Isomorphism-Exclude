module

public import GIReduce.Bound.Ordinary.Linked.Transport

@[expose] public section

/-!
# Reusing the top on the grouped table

The input still has the original number of rows and the same
numbering. A live row represents its entire component. Its answer
is the ternary union over the possible images of the chosen root.
Unused rows have the identity label action and no point constraints.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n l : ℕ} (t : Input d m s k n G Q)
    (A : Parts t.S.rows (Fin l))

def bundle : Input d m s k n G Q where
  system := A.grouped t.S
  source := t.source
  target := t.target
  cover := t.cover
  faithful := t.faithful
  generators := t.generators
  generated := t.generated
  numbered := t.numbered
  onto := t.onto
  incidence i x := (List.finRange k).any fun j => decide (A.head j = i) && t.incidence j x
  incidence_eq := by
    intro i x
    change _ ↔ ∃ j, A.head j = i ∧ x ∈ t.S.fiber j
    simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
      decide_eq_true_eq,t.incidence_eq]

theorem bundle_exact : (t.bundle A).solutions = t.solutions := A.grouped_solutions _ _ _

variable (M : Tables.Cells G k) (i j : Fin k)

def targets :=
  (List.finRange k).map fun v => if A.head v = j then M i v else none

def joined :=
  if A.head i = i then GeneratorCoset.merge (t.targets A M i j)
  else if i = j then some (GeneratorCoset.mk t.generators 1) else none

def assembled : Tables.Cells G k := fun i j => Tables.shrink t.coverNumbered (t.joined A M i j)

theorem assembled_short : ShortRows (t.assembled A M) m :=
  fun _ _ => Tables.shrink_compact _ _

def ExactBranches : Prop :=
  ∀ i v, values (M i v) = A.branch t.S i t.source t.target v

theorem targets_exact (h : t.ExactBranches A M) (hi : A.head i = i) :
    (⋃ z ∈ t.targets A M i j, (GeneratorCoset.interpret z).solutions) =
      (t.bundle A).cell i j := by
  ext g
  change _ ↔ g ∈ (A.grouped t.S).entry t.source t.target i j
  rw [A.grouped_live _ _ _ _ _ hi]
  simp only [Set.mem_iUnion,targets,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨z,⟨v,rfl⟩,hg⟩
    split at hg
    · rename_i he
      exact ⟨v,he,(h i v).le hg⟩
    exact False.elim hg
  rintro ⟨v,he,hg⟩
  exact ⟨M i v,⟨v,ite_eq_left he⟩,(h i v).ge hg⟩

theorem joined_exact (h : t.ExactBranches A M) :
    values (t.joined A M i j) = (t.bundle A).cell i j := by
  unfold joined
  split
  · rename_i hi
    have he := t.targets_exact A M i j h hi
    refine (GeneratorCoset.merge_correct _ ?_).trans he
    rw [he]
    exact A.grouped_closed _ _ _ _ _
  rename_i hi
  ext g
  change _ ↔ g ∈ (A.grouped t.S).entry t.source t.target i j
  rw [A.grouped_dummy _ _ _ _ _ hi]
  split
  · rename_i he
    refine ⟨fun _ => he,fun _ => ?_⟩
    change g ∈ RightSet (listGroup t.generators) 1
    rw [t.generated,mem_rightSet]
    exact Subgroup.mem_top _
  rename_i he
  exact ⟨fun h => False.elim h,fun h => (he h).elim⟩

theorem assembled_exact (h : t.ExactBranches A M) :
    (t.bundle A).GoodEntries (t.assembled A M) := by
  intro i j
  exact (Tables.shrink_exact _ _).trans (t.joined_exact A M i j h)

end GI.Faithful.Linked.Input
