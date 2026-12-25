module

public import GIReduce.Abelian.Heavy.Nodes
public import GIReduce.Bound.Height.Step
public import GITheory.Abelian.Heavy.Filter

@[expose] public section

/-!
# Implementing one intersection of simple kernels

The search only sees the generated subgroups. Every simple projection
is represented up to an isomorphism of its range, which leaves the
tests on the denominator and the commutator unchanged.
-/

namespace GI.Abelian.Heavy.Compute

open GI.Height.Compute GI.Service GI.Vector.Affine.Search Subgroup Function

variable {G X : Type} [Group G] {n : ℕ} (R : Node G n) (y : Projection G n)

def relevant := !(R.gens.all fun x => decide (y.p x = 1))

theorem relevant_iff : relevant R y ↔ ¬ R.group ≤ y.p.ker := by
  rw [relevant,Bool.not_eq_true',← Bool.not_eq_true,List.all_eq_true,← R.generated,
    listGroup,closure_le]
  simp only [decide_eq_true_eq]
  exact not_congr ⟨fun h x hx => h x hx,fun h _ hx => h hx⟩

variable [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (s : List G) (hs : listGroup s = ⊤) (A R : Node G (Fintype.card X))

def active := (simpleMaps D s hs A).filter (relevant R)

theorem active_length : (active D s hs A R).length ≤ Fintype.card X ^ 2 :=
  (List.length_filter_le _ _).trans (simpleMaps_length _ _ _ _)

theorem active_iff (x : G) :
    (∀ y ∈ active D s hs A R, y.p x = 1) ↔
      ∀ (T : Type) [Group T] [IsSimpleGroup T] [Group.IsPerfect T] (p : G →* T),
        Surjective p → A.group ≤ p.ker → ¬ R.group ≤ p.ker → p x = 1 := by
  constructor
  · intro h T _ _ _ p hp ha hr
    obtain ⟨y,hy,he⟩ := simpleMaps_complete D s hs A p hp ha
    have hr' := (relevant_iff R y).mpr (fun hl => hr (hl.trans he.ker.le))
    exact MonoidHom.mem_ker.mp (he.ker.le (MonoidHom.mem_ker.mpr
      (h y (List.mem_filter.mpr ⟨hy,hr'⟩))))
  · intro h y hy
    obtain ⟨hm,hr⟩ := List.mem_filter.mp hy
    exact h _ y.p y.onto (simpleMaps_sound _ _ _ _ hm) ((relevant_iff R y).mp hr)

def select := intersect D (NormalList.derived D.ρ D.points s 1 ++ A.gens) (active D s hs A R)

theorem select_length : (select D s hs A R).length ≤ Fintype.card X ^ 2 :=
  intersect_short _ _ _

theorem select_eq : listGroup (select D s hs A R) = selected A.group R.group := by
  ext x
  rw [select,intersect_iff,active_iff,listGroup_append,
    NormalList.derived_correct _ _ _ D.faithful D.covers hs,Subgroup.derivedSeries_one,A.generated]
  rfl

end GI.Abelian.Heavy.Compute
