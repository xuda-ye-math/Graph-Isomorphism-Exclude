module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.IdealTest

@[expose] public section

/-!
# Exactness of the diagonal matrix test

From a simultaneous ideal match, choose a left unit for each pair
of right identities, and arrange these units along a permutation
matrix. Conversely the forward and inverse matrix equations show
the two inclusions of ideals without any assumptions on the entries
of the row operation matrix.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

namespace IdealTest

open Matrix

variable {C Z G F : Type} [Ring C] [Group G] [Field F] [Algebra F C]
    [Fintype Z] [DecidableEq Z] (ρ : RightAction G Z)

def weighted (e : Equiv.Perm Z) (u : Z → Cˣ) : (RowOps Z C)ˣ where
  val := op (Matrix.of fun i j => if i = e j then (u j).val else 0)
  inv := op (Matrix.of fun i j => if j = e i then ((u i)⁻¹).val else 0)
  val_inv := by
    apply unop_injective
    rw [unop_mul,unop_one,unop_op,unop_op]
    ext i j
    simp only [Matrix.mul_apply,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,Matrix.one_apply,Equiv.apply_eq_iff_eq]
    by_cases h : i = j
    · subst j; rw [ite_eq_left rfl,ite_eq_left rfl,Units.inv_mul]
    rw [ite_eq_right h,ite_eq_right h,mul_zero]
  inv_val := by
    apply unop_injective
    rw [unop_mul,unop_one,unop_op,unop_op]
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single (e.symm i)]
    · simp only [Matrix.of_apply,Equiv.apply_symm_apply,ite_true,Matrix.one_apply]
      by_cases h : i = j
      · subst j; rw [ite_eq_left rfl,ite_eq_left rfl,Units.mul_inv]
      rw [ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero]
    · intro k _ h
      have ne : i ≠ e k := fun t => h (e.symm_apply_eq.mpr t).symm
      simp only [Matrix.of_apply,ite_eq_right ne,zero_mul]
    · simp

theorem applyDiagonal (g : G) (s : Cˣ) (T : (RowOps Z C)ˣ) (x : Z → C) (i j : Z) :
    ((pair (F := F) ρ).move g s T (Matrix.diagonal x)) i (ρ.act j g) =
      T.val.unop i j * x j * s.val := by
  rw [move,← ρ.act_mul,mul_inv_cancel,ρ.act_one,Matrix.mul_diagonal]

theorem lift (g : G) (s : Cˣ) (x y : Z → C)
    (h : ∀ j, ∃ t : Cˣ, t.val * x j * s.val = y (ρ.act j g)) :
    ∃ T : (RowOps Z C)ˣ, (pair (F := F) ρ).move g s T (Matrix.diagonal x) = Matrix.diagonal y := by
  choose t ht using h
  refine ⟨weighted (ρ.actEquiv g) t,?_⟩
  ext i j
  obtain ⟨k,rfl⟩ := (ρ.actEquiv g).surjective j
  change ((pair (F := F) ρ).move g s (weighted (ρ.actEquiv g) t) (Matrix.diagonal x)) i (ρ.act k g) =
    Matrix.diagonal y i (ρ.act k g)
  rw [applyDiagonal,Matrix.diagonal_apply]
  change (if i = ρ.act k g then (t k).val else 0) * _ * _ = _
  by_cases e : i = ρ.act k g
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl,ht]
  rw [ite_eq_right e,ite_eq_right e,zero_mul,zero_mul]

theorem undo (g : G) (s : Cˣ) (T : (RowOps Z C)ˣ) (M : Matrix Z Z C) :
    (pair (F := F) ρ).move g⁻¹ s⁻¹ T⁻¹ ((pair (F := F) ρ).move g s T M) = M := by
  ext i j
  rw [move,inv_inv,Matrix.mul_apply]
  simp_rw [move,← ρ.act_mul,mul_inv_cancel,ρ.act_one,← mul_assoc,← Finset.sum_mul]
  rw [← Matrix.mul_apply,← Matrix.mul_assoc,← unop_mul,Units.mul_inv,unop_one,
    Matrix.one_mul,mul_assoc,Units.mul_inv,mul_one]

variable {I J : Z → Ideal C} {x y : Z → C}

def Matches (I J : Z → Ideal C) (g : G) :=
  ∃ s : Cˣ, ∀ j a, a ∈ I j ↔ a * s.val ∈ J (ρ.act j g)

theorem solutions_iff (hx : ∀ j, PresentsIdeal (I j) (x j))
    (hy : ∀ j, PresentsIdeal (J j) (y j)) (g : G) :
    g ∈ (pair (F := F) ρ).solutions (Matrix.diagonal x) (Matrix.diagonal y) ↔ Matches ρ I J g := by
  constructor
  · rintro ⟨s,T,h⟩
    have u := undo (F := F) ρ g s T (Matrix.diagonal x)
    rw [h] at u
    refine ⟨s,fun j => (hx j).carry_of_mul (hy (ρ.act j g))
      (t := T.val.unop (ρ.act j g) j) (u := (T⁻¹).val.unop j (ρ.act j g)) ?_ ?_⟩
    · rw [← applyDiagonal (F := F) ρ g s T x,h,Matrix.diagonal_apply_eq]
    rw [← applyDiagonal (F := F) ρ g⁻¹ s⁻¹ T⁻¹ y,u,← ρ.act_mul,mul_inv_cancel,
      ρ.act_one,Matrix.diagonal_apply_eq]
  rintro ⟨s,h⟩
  exact ⟨s,lift (F := F) ρ g s x y fun j => (hx j).change (hy (ρ.act j g)) s (h j)⟩

end IdealTest

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
