module

public import GITheory.Bound.Diagonal.Canonical
public import GIReduce.Bound.Ordinary.Linked.Test
public import GIReduce.Bound.Ordinary.Linked.Price

@[expose] public section

/-!
# Detecting equality of row kernels by sifting

Sift the kernel of the top on each individual fiber. To compare
two resulting groups test their generator lists in both directions
on the other fiber. The independence test is then run once on the
grouped action.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)

def rowGens (i : Fin k) := t.fix (t.points i) t.generators

theorem rowGens_eq (i : Fin k) : listGroup (t.rowGens i) = t.S.rowKernel i := by
  rw [rowGens,t.fix_eq _ _ (t.mem_points i),t.generated,top_inf_eq]

theorem rowGens_length (i : Fin k) : (t.rowGens i).length ≤ t.width^6 :=
  t.fix_size _ ((Tables.Size.one t.dimensions.2.2.2.2.1).trans
    (Nat.pow_le_pow_right t.positive (by decide))) _ (t.points_length i)

def implies (i j : Fin k) :=
  (t.rowGens i).all fun g => (t.points j).all fun x => decide (t.S.points.act x g = x)

theorem implies_iff (i j : Fin k) :
    t.implies i j = true ↔ t.S.rowKernel i ≤ t.S.rowKernel j := by
  simp only [implies,List.all_eq_true,decide_eq_true_eq,t.mem_points]
  rw [← t.rowGens_eq i,listGroup,Subgroup.closure_le]
  constructor
  · intro h g hg
    have hi : g ∈ t.S.rowKernel i := (t.rowGens_eq i).le (Subgroup.subset_closure hg)
    exact ⟨hi.1,h g hg⟩
  exact fun h g hg => (h (show g ∈ {x | x ∈ t.rowGens i} from hg)).2

def equalRows (i j : Fin k) := t.implies i j && t.implies j i

theorem detects : t.S.Detects t.equalRows := by
  intro i j
  rw [equalRows,Bool.and_eq_true,t.implies_iff,t.implies_iff,le_antisymm_iff]

abbrev labeling := t.S.canonical t.equalRows t.detects t.onto

def regather : Input d m s k n G Q where
  system := t.labeling.grouped
  source := t.source
  target := t.target
  cover := t.cover
  faithful := t.faithful
  generators := t.generators
  generated := t.generated
  numbered := t.numbered
  onto := t.onto
  incidence i x := (List.finRange k).any fun j =>
    decide (t.labeling.label j = i) && t.incidence j x
  incidence_eq := by
    intro i x
    change _ ↔ ∃ j, t.labeling.label j = i ∧ x ∈ t.S.fiber j
    simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
      decide_eq_true_eq,t.incidence_eq]

theorem detected_iff : t.regather.test = true ↔ t.labeling.grouped.Independent :=
  t.regather.test_iff

end GI.Faithful.Linked.Input
