module

public import GITheory.Bound.Solvable.Action
public import GIReduce.Bound.Solvable.Characteristic

@[expose] public section

/-!
# Cutting by the stable derived group

Compute the terminal derived subgroup of the cover and form the
intermediate subgroup B[D,U]. This operation never lists the
quotient. If no proper cut is possible, either the action is
solvable or every nonzero equivariant quotient of the section has
nonsolvable action.
-/

namespace GI.Faithful.Layer

open Subgroup ChiefStep

variable {d : ℕ} (J : TopBase d)

def tail : Slice J where
  group := Subgroup.derivedSeries J.cover.group (J.degree^2)
  normal := Subgroup.derivedSeries_normal _ _
  gens := NormalList.derived J.domain.ρ J.domain.points J.cover.generators (J.degree^2)
  generated := NormalList.derived_correct _ _ _ J.domain.faithful J.domain.covers J.cover.generated _
  length := by
    have h := NormalList.derived_length J.domain.ρ J.domain.points J.cover.generators
      J.domain.faithful J.domain.covers (J.degree^2)
    rwa [Nat.card_fin,← sq] at h

theorem action_test {B U : Subgroup J.cover.group} [B.Normal] [U.Normal] :
    SolvableSection B U ↔ ⁅(tail J).group,U⁆ ≤ B := by
  have h := card_le_degree_pow J.domain.ρ J.domain.faithful
  rw [Nat.card_fin,← sq] at h
  exact section_criterion h

namespace Slice

variable {J} (B U : Slice J)

def cut : Slice J :=
  let l := NormalList.commutators (tail J).gens U.gens
  ofList J (B.group ⊔ ⁅(tail J).group,U.group⁆)
    (B.gens ++ J.domain.normal J.cover.generators l) (by
      have : (listGroup (tail J).gens).Normal := (tail J).generated.symm ▸ (tail J).normal
      have : (listGroup U.gens).Normal := U.generated.symm ▸ U.normal
      rw [listGroup_append,B.generated,J.domain.normal_eq J.cover.generated,
        NormalList.commutators_generate,(tail J).generated,U.generated])

theorem lower : B.group ≤ (B.cut U).group := le_sup_left

theorem upper (h : B.group ≤ U.group) : (B.cut U).group ≤ U.group :=
  sup_le h (commutator_le_right _ _)

theorem cut_iff : (B.cut U).group ≤ B.group ↔ SolvableSection B.group U.group := by
  rw [action_test J]
  exact ⟨fun h => le_sup_right.trans h,fun h => sup_le le_rfl h⟩

def NoSolvable : Prop := ∀ M : Subgroup J.cover.group, ∀ _ : M.Normal,
  B.group ≤ M → M < U.group → ¬ SolvableSection M U.group

theorem noSolvable_iff (hu : B.group ≤ U.group) : B.NoSolvable U ↔ U.group ≤ (B.cut U).group := by
  constructor
  · intro h
    by_contra hn
    have he := B.upper U hu
    exact h (B.cut U).group (B.cut U).normal (B.lower U) (lt_of_le_not_ge he hn)
      ((action_test J).mpr le_sup_right)
  · intro h M hn hl hh he
    exact hh.not_ge (h.trans (sup_le hl ((action_test J).mp he)))

theorem vector_of_classified (h : B.group < U.group)
    (hc : B.Classified U) (hs : SolvableSection B.group U.group) :
    B.VectorLayer U := by
  let _ := section_normal (B := B.group) (U := U.group)
  have := B.nontrivial U h
  rcases hc with ⟨he,_⟩|⟨hp,_⟩
  · exact B.vectorLayer U h he
  exact False.elim (action_imperfect (B.factor U) hs hp)

end Slice
end GI.Faithful.Layer
