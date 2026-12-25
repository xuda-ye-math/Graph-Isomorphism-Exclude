module

public import GITheory.Group.Height.Outer.Order.Similarities
public import GITheory.Group.Height.Outer.Orthogonal.Quotient.Block

@[expose] public section

/-!
# From semilinear coordinates to an orthogonal outer order

The ordered-pair image has index at most three in the outer group.
Its class labels cost two field entries and one class in the
abelianization of the complementary isometry group.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal GI.Simple

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] [Finite T] [IsSimpleGroup T] {R : QuadraticForm F Z}
    (hr : Regular R) (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R))
    (h : ∀ a : pair hr q, ∃ σ : RingAut F, ∃ m : F, m ≠ 0 ∧
      (∀ c x, coord hr q hk a (c • x) = σ c • coord hr q hk a x) ∧
      (∀ x, R (coord hr q hk a x) = m * σ (R x)))

include hq h

theorem outer_count_of_semilinear : Nat.card (Outer T) ≤ 3 * (Nat.card F)^38 := by
  rw [← (project hr q).range.index_mul_card]
  refine Nat.mul_le_mul (project_index hr q hq hk) ?_
  exact Full.similarity_count hr.nondeg (project hr q) (coord hr q hk) h
    (fun a b _ hg he => same_outer_of_block hr q hq hk a b hg (fun x => (he x).symm))

theorem outer_degree_of_semilinear {d : ℕ} (hd : EmbedsSym d T) :
    Nat.card (Outer T) ≤ d^78 := by
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  have : Nontrivial Z := Module.finrank_pos_iff.mp hr.nontrivial
  obtain ⟨z,hz⟩ := exists_ne (0 : Z)
  have hf : Nat.card F ≤ d^2 := (degree hz le_rfl q hk hd).trans
    (by rw [pow_two]; exact Nat.mul_le_mul_right _ hd.two_le)
  have ht : 3 ≤ d^2 := (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left hd.two_le _)
  refine (outer_count_of_semilinear hr q hq hk h).trans ?_
  rw [show 78 = 2+2*38 by decide,pow_add d,pow_mul d]
  exact Nat.mul_le_mul ht (Nat.pow_le_pow_left hf _)

end GI.Height.OuterBudget.Quad
