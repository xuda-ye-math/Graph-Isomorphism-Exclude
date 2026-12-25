module

public import GITheory.Table.Label.Refined

@[expose] public section

/-!
# Branching on the target restriction

Fix any one source fragment. Each target class gives a recursive table
on the corresponding retained fragments. The inherited constraints
recover the original match in every branch, and every original solution
chooses a branch. Consequently the union is ternary closed.
-/

namespace GI.Tables.Label

variable {H I J : Type*} [Group H] {M K P : Subgroup H} {g : H}
    (L : Side H I) (R : Side H J) (T : I → J → Set H)
    (P Q : Subgroup H) [DecidablePred (· ∈ Q)] (l : List H)

def branch (u : I × H) (v : J × H) :=
  grouped (L.fragments l) (R.fragments l) (refined L R T P) Q u v

def targets := ((R.fragments l).groups Q).rows

variable {P Q l} (hp : Reps P M l) (hm : M ≤ K) (hq : P ≤ Q) (hr : Reaches M K Q)
    (hl : L.Common K) (ht : R.Common K) {u : I × H} (hu : u ∈ (L.fragments l).rows)

include hp hm hq hr hl ht hu

theorem branch_subset {v : J × H} (hv : v ∈ targets R Q l) :
    branch L R T P Q l u v ⊆ Match L R T := by
  intro g hg
  have hv' := ((R.fragments l).groups_sub Q).subset hv
  constructor
  · intro i hi
    obtain ⟨a,ha⟩ := L.retained hp hm hq hr hl hu i hi
    obtain ⟨⟨j,b⟩,hb,he⟩ := hg.1 _ ha
    have hj := (R.fragment_mem l j b).mp (List.mem_filter.mp hb).1
    exact ⟨j,hj.1,he.1⟩
  · intro j hj
    obtain ⟨b,hb⟩ := R.retained hp hm hq hr ht hv' j hj
    obtain ⟨⟨i,a⟩,ha,he⟩ := hg.2 _ hb
    have hi := (L.fragment_mem l i a).mp (List.mem_filter.mp ha).1
    exact ⟨i,hi.1,he.1⟩

variable (he : Moves L R T M)

include he

theorem split :
    (⋃ v ∈ targets R Q l, branch L R T P Q l u v) = Match L R T := by
  apply Set.Subset.antisymm
  · intro g hg
    obtain ⟨v,hv,h⟩ := Set.mem_iUnion₂.mp hg
    exact branch_subset L R T hp hm hq hr hl ht hu hv h
  intro g hg
  have ha := all_fragments L R T hp he hg
  obtain ⟨w,hw,he'⟩ := ha.1 u hu
  obtain ⟨v,hv,hw'⟩ := (R.fragments l).group_of Q hw
  have hm' := refined_moves L R T P l
  have hc := ((hm' hu hw he').mono hq).trans (((R.fragments l).fiber_iff Q v w).mp hw').2.symm
  exact Set.mem_iUnion₂.mpr ⟨v,hv,fiber_match _ _ _ Q hq hm' ha hc⟩

theorem branches_closed (h : Rectangle T) :
    TernaryClosed (⋃ v ∈ targets R Q l, branch L R T P Q l u v) := by
  rw [split L R T hp hm hq hr hl ht hu he]
  exact match_closed L R T h

end GI.Tables.Label
