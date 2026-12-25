module

public import GITheory.Group.LinearRoot.RankTwo
public import Mathlib.FieldTheory.Finite.Extension

@[expose] public section

/-!
# A large additive group in projective degree one higher

For a finite extension E/F, work on E × F over F. Translations on the
affine chart give an additive group isomorphic to E. Multiplication
by any unit of E normalizes it. Raising the multiplication matrix to
the power |F|−1 puts it in the special linear group.
-/

namespace GI.LinearRoot

open Matrix Module

variable {E F ι : Type*} [Field E] [Field F] [Algebra F E] [Fintype ι] [DecidableEq ι]

namespace Chart

noncomputable def shift (F : Type*) [Field F] [Algebra F E] (x : E) : End F (E × F) where
  toFun z := (z.1 + z.2 • x,z.2)
  map_add' z w := by simp [add_smul,add_add_add_comm]
  map_smul' c z := by simp [smul_add,mul_smul]

noncomputable def scale (F : Type*) [Field F] [Algebra F E] (c : E) : End F (E × F) where
  toFun z := (c * z.1,z.2)
  map_add' z w := by simp [mul_add]
  map_smul' a z := by simp

variable (F)

theorem shift_add (x y : E) : shift F (x + y) = shift F x * shift F y := by
  ext z <;> simp [shift,smul_add,add_comm]

theorem shift_zero : shift F (0 : E) = 1 := by
  ext z <;> simp [shift]

theorem scale_mul (a b : E) : scale F (a * b) = scale F a * scale F b := by
  ext z <;> simp [scale,mul_assoc]

theorem scale_one : scale F (1 : E) = 1 := by
  ext z <;> simp [scale]

theorem scale_shift (a x : E) : scale F a * shift F x = shift F (a * x) * scale F a := by
  ext z <;> simp [scale,shift]

theorem shift_nsmul (n : ℕ) (x : E) : shift F (n • x) = shift F x ^ n := by
  induction n with
  | zero => rw [zero_smul,shift_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,shift_add,ih,pow_succ]

theorem scale_pow (n : ℕ) (a : E) : scale F (a ^ n) = scale F a ^ n := by
  induction n with
  | zero => rw [pow_zero,scale_one,pow_zero]
  | succ n ih => rw [pow_succ,scale_mul,ih,pow_succ]

variable {F} (b : Basis ι F (E × F))

local notation "m" => LinearMap.toMatrixAlgEquiv b

theorem shift_det [Finite F] (x : E) : (m (shift F x)).det = 1 := by
  let := Fintype.ofFinite F
  have hz : Fintype.card F • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul F,Nat.cast_card_eq_zero,zero_smul]
  rw [← FiniteField.pow_card (m (shift F x)).det, ← det_pow, ← map_pow,
    ← shift_nsmul,hz,shift_zero,map_one,det_one]

theorem scale_det [Finite F] (c : Eˣ) :
    (m (scale F ((c : E) ^ (Nat.card F - 1)))).det = 1 := by
  let := Fintype.ofFinite F
  have he : m (scale F (c : E)) * m (scale F (c⁻¹ : Eˣ).val) = 1 := by
    rw [← map_mul,← scale_mul,Units.mul_inv,scale_one,map_one]
  rw [Nat.card_eq_fintype_card,scale_pow,map_pow,det_pow]
  exact FiniteField.pow_card_sub_one_eq_one _ (det_ne_zero_of_right_inverse he)

theorem scalar_shift (x : E) (a : F) (ha : Matrix.scalar ι a = m (shift F x)) :
    x = 0 := by
  have he : algebraMap F (End F (E × F)) a = shift F x := by
    apply (m).injective
    rw [AlgEquiv.commutes, ← ha]
    rfl
  have hf := congrArg (fun u : End F (E × F) => (u (0,1)).1) he
  simpa [Module.algebraMap_end_apply,shift] using hf.symm

variable [Finite F]

noncomputable def lift (x : E) : SpecialLinearGroup ι F :=
  ⟨m (shift F x),shift_det b x⟩

theorem lift_add (x y : E) : lift b (x+y) = lift b x * lift b y := by
  apply Subtype.ext
  change m (shift F (x+y)) = m (shift F x) * m (shift F y)
  rw [shift_add,map_mul]

theorem lift_zero : lift b 0 = 1 := by
  apply Subtype.ext
  change m (shift F 0) = 1
  rw [shift_zero,map_one]

noncomputable def project (x : E) : ProjectiveSpecialLinearGroup ι F :=
  QuotientGroup.mk' _ (lift b x)

theorem project_add (x y : E) : project b (x+y) = project b x * project b y := by
  simp only [project,lift_add,map_mul]

theorem project_injective [Nonempty ι] : Function.Injective (project b) := by
  intro x y h
  have he : project b (x-y) = 1 := by
    rw [sub_eq_add_neg,project_add,h,← project_add,add_neg_cancel,project,lift_zero,map_one]
  have hc := (QuotientGroup.eq_one_iff (lift b (x-y))).mp he
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact sub_eq_zero.mp
    (scalar_shift b (x-y) _ (SpecialLinearGroup.scalar_eq_self_of_mem_center hc i))

include b in
theorem power [Nonempty ι] :
    PowerScalars (ProjectiveSpecialLinearGroup ι F) E (Nat.card F - 1) := by
  refine ⟨project b,project_injective b,project_add b,fun c => ?_⟩
  let t : SpecialLinearGroup ι F :=
    ⟨m (scale F ((c : E) ^ (Nat.card F - 1))),scale_det b c⟩
  refine ⟨QuotientGroup.mk' _ t,fun x => ?_⟩
  rw [project,project,← map_mul,← map_mul]
  apply congrArg
  apply Subtype.ext
  let a := (c : E) ^ (Nat.card F - 1)
  change m (scale F a) * m (shift F x) = m (shift F (a*x)) * m (scale F a)
  rw [← map_mul, ← map_mul,scale_shift]

end Chart

open scoped MatrixGroups

/-- A faithful action of PSL on a space of dimension n+2 has
degree at least the size of an n-dimensional vector space. -/
theorem degree [Finite F] {n d : ℕ} (h : EmbedsSym d PSL(n+2,F)) :
    Nat.card F ^ n ≤ d := by
  let p := ringChar F
  let : CharP F p := ringChar.charP _
  let : NeZero p := ⟨CharP.char_ne_zero_of_finite F _⟩
  let : Fact p.Prime := CharP.char_is_prime_of_pos F p
  let E := FiniteField.Extension F p (n+1)
  have he : finrank F (E × F) = n+2 := by
    rw [Module.finrank_prod,Module.finrank_self]
    exact congrArg Nat.succ (FiniteField.finrank_extension F p (n+1))
  let b := Module.finBasisOfFinrankEq F (E × F) he
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hk := h.field_size (Chart.power b) (by omega)
  change Nat.card (FiniteField.Extension F p (n+1)) ≤ _ at hk
  rw [FiniteField.natCard_extension,pow_succ,mul_comm] at hk
  exact Nat.le_of_mul_le_mul_left
    (hk.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) (by omega)

end GI.LinearRoot
