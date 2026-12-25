module

public import GITheory.Group.Height.Outer.PSU.Base.Gram
public import GITheory.Group.Height.Outer.PSL.Normalizer.Conjugation

@[expose] public section

/-!
# Descent of the special unitary plane

A determinant-one matrix preserves the skew alternating matrix by
transpose. The unitary condition imposes the same preservation law by
conjugate transpose. Cancelling the nonsingular factors shows that all
entries must belong to the fixed field.
-/

namespace GI.Height.OuterBudget.Unitary.RankOne

open Matrix Projective
open scoped MatrixGroups

variable {F : Type*} [Field F] [StarRing F] {z a : F}

omit [StarRing F] in
theorem intertwine (T : GL (Fin 2) F) (g : SL(2,F)) :
    (glSpecial T g).val * T.val = T.val * g.val := by
  rw [glSpecial_val,mul_assoc,show T⁻¹.val * T.val = 1 from T.inv_val,mul_one]

theorem unitary_iff_gram (T : GL (Fin 2) F) (g : SL(2,F)) :
    (glSpecial T g).val ∈ unitaryGroup (Fin 2) F ↔
      star g.val * (star T.val * T.val) * g.val = star T.val * T.val := by
  let M := (glSpecial T g).val
  have h : star T.val * (star M * M) * T.val = star g.val * (star T.val * T.val) * g.val := by
    calc
      _ = star (M * T.val) * (M * T.val) := by rw [star_mul]; simp only [mul_assoc]
      _ = star (T.val * g.val) * (T.val * g.val) := by rw [show M * T.val = _ from intertwine T g]
      _ = _ := by rw [star_mul]; simp only [mul_assoc]
  rw [mem_unitaryGroup_iff',← h]
  change star M * M = 1 ↔ _
  constructor
  · intro he
    rw [he,mul_one]
  intro he
  apply T.isUnit.star.mul_left_cancel
  apply T.isUnit.mul_right_cancel
  rw [he,mul_one]

theorem fixed_iff (hz : star z ≠ z) (ha : star a * a = -1) (g : SL(2,F)) :
    (glSpecial (basis hz ha) g).val ∈ unitaryGroup (Fin 2) F ↔
      ∀ i j, star (g.val i j) = g.val i j := by
  rw [unitary_iff_gram,basis_gram]
  have hT := (basis hz ha).isUnit
  have hJ : IsUnit (gram z) := by rw [← basis_gram hz ha]; exact hT.star.mul hT
  have hg : IsUnit g.val := (SpecialLinearGroup.toGL g).isUnit
  constructor
  · intro he i j
    have h : star g.val = g.valᵀ := by
      apply hJ.mul_right_cancel
      apply hg.mul_right_cancel
      rw [he,alternating]
    exact congrArg (fun M => M j i) h
  intro h
  have he : star g.val = g.valᵀ := Matrix.ext fun i j => h j i
  rw [he,alternating]

end GI.Height.OuterBudget.Unitary.RankOne
