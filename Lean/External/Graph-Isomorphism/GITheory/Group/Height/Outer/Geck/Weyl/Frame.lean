module

public import GITheory.Group.Height.Outer.Geck.Weyl.Character
public import GITheory.Group.Height.Outer.Geck.Line.Basic

@[expose] public section

/-!
# Diagonal conjugation in an arbitrary root frame

A monomial representative permutes the diagonal characters as it
permutes the roots. The opposite column in a frame therefore records
the inverse character of the desired root, independently of the sign
and the simple root chosen for the frame.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] {b : P.Base} {K : Type*} [Field K] {j : ι}

theorem Moves.entry_ne {w : P.weylGroup} {g : Rep b K} (h : Moves w g) (i : ι) :
    matrix g (.inr (P.weylGroupToPerm w i)) (.inr i) ≠ 0 := by
  have he : (matrix g⁻¹ * matrix g) (.inr i) (.inr i) ≠ 0 := by
    rw [← matrix_mul,inv_mul_cancel,matrix_one,Matrix.one_apply_eq]
    exact one_ne_zero
  rw [Matrix.mul_apply] at he
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hh := (mul_ne_zero_iff.mp hk).2
  have hw := h k (.inr i) hh
  rw [weight_inr,P.weylGroup_apply_root] at hw
  cases k with
  | inl k => exact (P.ne_zero _ hw.symm).elim
  | inr k =>
    rw [weight_inr] at hw
    rwa [← P.root.injective hw]

variable [P.IsReduced]

def pullDiagonal (g : monomial b K) (d : diagonal b K) : diagonal b K :=
  ⟨g.val⁻¹ * d.val * g.val,(Subgroup.mem_normalizer_iff''.mp
    (monomial_normalizes_diagonal b K g.property) d.val).mp d.property⟩

theorem diagonalCharacter_pull (s : Coloring b) (g : monomial b K) (d : diagonal b K) (i : ι) :
    diagonalCharacter b K i (pullDiagonal g d) =
      diagonalCharacter b K (P.weylGroupToPerm (weylHom b K g) i) d := by
  have he : g.val * (pullDiagonal g d).val = d.val * g.val := by
    change g.val * (g.val⁻¹ * d.val * g.val) = _
    group
  have hm := congrArg matrix he
  rw [matrix_mul,matrix_mul,diagonal_matrix s (pullDiagonal g d).property,
    diagonal_matrix s d.property] at hm
  let k := P.weylGroupToPerm (weylHom b K g) i
  have hv := congrArg (fun A : Mat b K => A (.inr k) (.inr i)) hm
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diag_apply] at hv
  apply Units.ext
  apply mul_left_cancel₀ ((moves_of_mem g).entry_ne i)
  rw [mul_comm (matrix d.val _ _) _] at hv
  exact hv

theorem diagonal_conj_entry (s : Coloring b) (d : diagonal b K) (g : Rep b K)
    (i : b.support) (k : ι) :
    (matrix (d.val * g * d.val⁻¹) - 1) (.inl i) (.inr k) =
      ((diagonalCharacter b K k d)⁻¹).val *
        (matrix g - 1) (.inl i) (.inr k) := by
  have hd : matrix d.val (.inl i) (.inl i) = 1 := by
    rw [matrix_apply,diagonal_left s d.property]
    simp
  have he : matrix d.val⁻¹ (.inr k) (.inr k) = ((diagonalCharacter b K k d)⁻¹).val := by
    rw [← map_inv]
    rfl
  have hdi : d.val⁻¹ ∈ diagonal b K := (diagonal b K).inv_mem d.property
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply_ne (by simp),sub_zero,sub_zero,
    matrix_mul,matrix_mul,diagonal_matrix s d.property,diagonal_matrix s hdi,
    Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diag_apply,Matrix.diag_apply,hd,he,one_mul,
    mul_comm]

theorem Frame.hit_opposite (C : Frame b K j) :
    P.weylGroupToPerm (weylHom b K C.g) (source C.i (!C.minus)) = P.reflectionPerm j j := by
  have he : source C.i (!C.minus) =
      P.reflectionPerm (source C.i C.minus) (source C.i C.minus) := by
    cases C.minus
    · rfl
    · exact (P.indexNeg.neg_neg C.i).symm
  apply P.root.injective
  rw [he,← P.weylGroup_apply_root,P.root_reflectionPerm,P.reflection_apply_self,
    smul_neg,P.weylGroup_apply_root,C.hit,P.root_reflectionPerm,P.reflection_apply_self]

theorem Frame.read_diagonal (s : Coloring b) (C : Frame b K j) (d : diagonal b K) (g : Rep b K) :
    C.read (d.val * g * d.val⁻¹) = (rootCharacter b K j d).val * C.read g := by
  have he : C.g.val⁻¹ * (d.val * g * d.val⁻¹) * C.g.val =
      (pullDiagonal C.g d).val * (C.g.val⁻¹ * g * C.g.val) * (pullDiagonal C.g d).val⁻¹ := by
    simp only [pullDiagonal]
    group
  rw [Frame.read,Frame.read,he,diagonal_conj_entry s,diagonalCharacter_pull s,C.hit_opposite]
  rfl

end GI.Geck.Bruhat
end
