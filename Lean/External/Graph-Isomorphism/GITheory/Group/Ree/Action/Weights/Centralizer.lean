module

public import GITheory.Group.Ree.Action.Weights.Separation
public import GITheory.Group.Ree.Action.Weights.Torus

@[expose] public section

/-!
# The centralizer of the split torus

One torus element with seven distinct eigenvalues suffices. Comparing
individual matrix entries shows that its centralizer in the matrix
algebra consists of diagonal matrices.
-/

namespace GI.Ree

variable {F : Type*} [Field F] {π : F ≃+* F}

theorem diagonal_of_commute_D {t : Fˣ} (ht : Function.Injective (weights π t))
    {M : Mat F} (hm : D π t * M = M * D π t) :
    ∀ i j, i ≠ j → M i j = 0 := by
  intro i j hij
  have he := congrArg (fun A : Mat F => A i j) hm
  change (D π t * M) i j = (M * D π t) i j at he
  rw [D,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (M i j)] at he
  by_contra hn
  exact hij (ht (mul_right_cancel₀ hn he))

private theorem diagonal_eq {M : Mat F} (h : ∀ i j, i ≠ j → M i j = 0) :
    M = Matrix.diagonal (Matrix.diag M) := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.diag_apply]
  rw [h i j he,Matrix.diagonal_apply_ne _ he]

variable [CharP F 3]

theorem mem_centralizer_H_of_diagonal {g : group π}
    (hg : ∀ i j, i ≠ j → g.val.val i j = 0) :
    g ∈ Subgroup.centralizer (H π : Set (group π)) := by
  apply Subgroup.mem_centralizer_iff.mpr
  intro k hk
  obtain ⟨t,rfl⟩ := (mem_H π k).mp hk
  apply Subtype.ext
  apply Units.ext
  change D π t * g.val.val = g.val.val * D π t
  rw [D,diagonal_eq hg]
  exact Matrix.commute_diagonal _ _

variable [Finite F]

theorem centralizer_diagonal (hπ : Twist π) (hq : 27 ≤ Nat.card F) {g : group π}
    (hg : g ∈ Subgroup.centralizer (H π : Set (group π))) :
    ∀ i j, i ≠ j → g.val.val i j = 0 := by
  obtain ⟨t,ht⟩ := exists_injective_weights hπ hq
  apply diagonal_of_commute_D ht
  exact congrArg (fun a : group π => a.val.val)
    (Subgroup.mem_centralizer_iff.mp hg _ (diagonal_mem_H π t))

theorem mem_centralizer_H_iff (hπ : Twist π) (hq : 27 ≤ Nat.card F) {g : group π} :
    g ∈ Subgroup.centralizer (H π : Set (group π)) ↔
      ∀ i j, i ≠ j → g.val.val i j = 0 :=
  ⟨centralizer_diagonal hπ hq,mem_centralizer_H_of_diagonal⟩

theorem centralizer_H_abelian (hπ : Twist π) (hq : 27 ≤ Nat.card F) :
    IsMulCommutative (Subgroup.centralizer (H π : Set (group π))) := by
  apply isMulCommutative_iff.mpr
  intro x y
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change x.val.val.val * y.val.val.val = y.val.val.val * x.val.val.val
  rw [diagonal_eq (centralizer_diagonal hπ hq x.property),
    diagonal_eq (centralizer_diagonal hπ hq y.property)]
  exact Matrix.commute_diagonal _ _

end GI.Ree
