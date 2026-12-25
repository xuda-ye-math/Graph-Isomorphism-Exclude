module

public import GITheory.Group.Linear.Family.Restriction

@[expose] public section

/-!
# Splitting the factors at an invariant subspace

A group acting trivially on both sides of the subspace is represented
by commuting shears. A perfect group with nontrivial image cannot have
that property, so each active index can be assigned to one side.
-/

namespace GI.Linear.Family.Invariant

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {s : Finset ι} {f : ∀ i, G i →* (V ≃ₗ[K] V)}
    {U : Submodule K V} (hu : Invariant s f U)

theorem fixed {i : ι} (hi : i ∈ s) (he : hu.restrict i = 1)
    (g : G i) (x : V) (hx : x ∈ U) : f i g x = x := by
  exact (hu.restrict_apply hi g ⟨x,hx⟩).symm.trans
    (congrArg (fun p : G i →* (U ≃ₗ[K] U) => (p g ⟨x,hx⟩).val) he)

theorem difference {i : ι} (hi : i ∈ s) (he : hu.quotient i = 1)
    (g : G i) (x : V) : f i g x - x ∈ U := by
  apply (Submodule.Quotient.eq U).mp
  exact (hu.quotient_apply hi g x).symm.trans
    (congrArg (fun p : G i →* ((V ⧸ U) ≃ₗ[K] V ⧸ U) => p g (U.mkQ x)) he)

theorem shears {i : ι} (hi : i ∈ s) (hr : hu.restrict i = 1) (hq : hu.quotient i = 1) :
    IsMulCommutative (f i).range := by
  apply isMulCommutative_iff.mpr
  rintro ⟨_,⟨g,rfl⟩⟩ ⟨_,⟨k,rfl⟩⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have hg := hu.fixed hi hr g _ (hu.difference hi hq k x)
  have hk := hu.fixed hi hr k _ (hu.difference hi hq g x)
  rw [map_sub,sub_eq_iff_eq_add] at hg hk
  change f i g (f i k x) = f i k (f i g x)
  rw [hg,hk,sub_add_eq_add_sub,sub_add_eq_add_sub,add_comm (f i k x)]

variable [∀ i, Group.IsPerfect (G i)]

theorem split [DecidableEq ι] (ha : Active s f) :
    ∃ t u : Finset ι, t ⊆ s ∧ u ⊆ s ∧ Disjoint t u ∧ t ∪ u = s ∧
      Active t hu.restrict ∧ Active u hu.quotient := by
  classical
  let P := fun i => hu.restrict i ≠ 1
  refine ⟨s.filter P,s.filter (fun i => ¬ P i),Finset.filter_subset _ _,
    Finset.filter_subset _ _,?_,?_,
    fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  · exact Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  · ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    tauto
  intro i hi he
  obtain ⟨his,hp⟩ := Finset.mem_filter.mp hi
  exact ha.noncommuting his (hu.shears his (not_not.mp hp) he)

end GI.Linear.Family.Invariant
