module

public import GITheory.Auxiliary.Projection.Lifts

@[expose] public section

/-!
# The corrected permutation generators suffice at every step

Differences with the passing lift over the identity give the next
source lifts. The first projection need not be faithful on pairs.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

variable [Finite (RowEnd F V)] {U : Submodule F V}

namespace Side.Lifts

variable (l : A.Lifts U)

theorem within {D : Subalgebra F (RowEnd F V)} (h : l.atoms ⊆ D) :
    A.allowed U ≤ A.inside D := by
  rw [← l.generate]
  apply sup_le
  · apply (Subgroup.closure_le _).mpr
    exact fun t ht => h (Or.inr (List.mem_map.mpr ⟨t,ht,rfl⟩))
  · rintro ⟨g,u⟩ ⟨ht,he⟩
    have hg : g = 1 := he
    subst g
    have ht' : (A.matrix (1,u)).val ∈ preserve U := ht
    change (A.matrix (1,u)).val ∈ D
    apply h
    left
    exact ⟨by rw [A.correction]; exact extend_mem u,ht'⟩

theorem generate_algebra {D : Subalgebra F (RowEnd F V)} (h : l.atoms ⊆ D) :
    generated A.operators U ≤ D := by
  apply Algebra.adjoin_le
  rintro a ⟨ha|⟨t,rfl⟩,hu⟩
  · exact h (Or.inl ⟨ha,hu⟩)
  · exact l.within h hu

theorem algebra_eq : Algebra.adjoin F l.atoms = generated A.operators U :=
  le_antisymm (Algebra.adjoin_le l.contained) (l.generate_algebra Algebra.subset_adjoin)

end Side.Lifts

namespace Stage

variable {S : Stage A.operators B.operators x}

theorem Pass.lift {u : A.coeffˣ} {t : A.Pair}
    (hu : S.Pass y (A.matrix (1,u))) (ht : S.Pass y (A.matrix t)) :
    t*(1,u)⁻¹ ∈ A.allowed S.newU := by
  apply S.new_left.detect _ (A.mat_mem _)
  change push x (A.matrix (t*(1,u)⁻¹)) ∈ S.newU
  apply hu.forward (A.mat_mem _)
  rw [← map_mul,inv_mul_cancel_right]
  exact ht

end Stage

end GI.Auxiliary.Projection
