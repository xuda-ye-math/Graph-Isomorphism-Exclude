module

public import GIReduce.LogSquared.Positions.TreeFocusStabilizer

@[expose] public section

/-!
# Separate a perfect group on the positions of its covering batch under the classification hypothesis
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
namespace Focus
variable {G H I : Type} [Group G] [Group H] (A : Named G I)
    (φ : H →* G) (B : Finset I)
variable [DecidableEq I] (L : Subgroup H) {t k : ℕ}

variable [Fintype I] [∀ i, Finite (A.E i)] [Finite H]
    {P R : Type} [Group P] [Group.IsPerfect P] [Ring R] [Finite R]
    (D : UnitSection H R) (τ : P →* L)

theorem separate (main : CFSG) (hc : (names A (φ.comp L.subtype) B).Central)
    (hm : A.movement ((φ.comp L.subtype).comp τ).range ≤ 4*t)
    (h : ∀ g : P, ∀ i : Index A B t Test.familyCap,
      (D.s (τ g).val : R) ∈ D.span ((marksAt A φ B t Test.familyCap).stabilizer i ⊓ L))
    (g : P) : ∃ u : D.Bˣ, (D.s (τ g).val : R) = ((u : D.B) : R) := by
  let A' := names A (φ.comp L.subtype) B
  have hmov : A'.movement τ.range ≤ 4*t := by
    rw [MonoidHom.range_comp] at hm
    exact (movement A _ B τ.range).trans hm
  have ht : A'.tupleBound Test.familyCap := by
    intro i
    let _ : Finite (A'.E i) := inferInstanceAs (Finite (A.E i.val))
    intro H' T _ _ _ _ _ ρ π hp he
    exact tuple_of_cfsg main ρ π hp he
  have : Group.IsPerfect τ.range := perfect_image τ.rangeRestrict τ.rangeRestrict_surjective
  refine A'.frame_separation τ.range hmov hc ht (sectionAlong D L.subtype) ?_ (τ g) ⟨g,rfl⟩
  rintro x hx _ ⟨u,rfl⟩
  rw [span_along,row_image A φ B L x hx]
  exact h u _

end Focus
end Batch

end Mixed
end GI.LogSquared.Positions
end

