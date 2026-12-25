module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Tree
public import GITheory.Auxiliary.SingleExponential.Components.Subfields.Linear
public import GITheory.Auxiliary.SingleExponential.Central.Comparison
public import GITheory.Auxiliary.SingleExponential.Central.FamilyWidth
public import GITheory.Auxiliary.SingleExponential.Operators.Rule
public import GITheory.Algebra.Finite.Blocks
public import GITheory.Algebra.Finite.InnerMatrix
public import Mathlib.RingTheory.SimpleRing.Field

@[expose] public section

/-!
# Kronecker factorization and finite simple matrix blocks

First part of the arrow conversion of PP 6·11 (`lem::convert`).
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Central
open GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.Projection
open GI.FiniteAlgebra GI.Position.Batches Module Matrix MulOpposite
open scoped Kronecker

/-! ## Section 1: Kronecker factorization and finite simple matrix blocks -/

section KroneckerMatrix

variable {E : Type*} [Field E] {q d : ℕ}

/-- Row multiplication by a Kronecker product `A ⊗ₖ δ` on `Fin q × Fin d → E`. -/
def kronMap (A : Matrix (Fin q) (Fin q) E) (δ : Matrix (Fin d) (Fin d) E) :
    End E (Fin q × Fin d → E) where
  toFun v := v ᵥ* (A ⊗ₖ δ)
  map_add' x y := Matrix.add_vecMul _ x y
  map_smul' c x := Matrix.smul_vecMul c x _

theorem kronMap_apply (A : Matrix (Fin q) (Fin q) E) (δ : Matrix (Fin d) (Fin d) E)
    (v : Fin q × Fin d → E) :
    kronMap A δ v = v ᵥ* (A ⊗ₖ δ) := rfl

theorem kronMap_single (A : Matrix (Fin q) (Fin q) E) (δ : Matrix (Fin d) (Fin d) E)
    (r s : Fin q) (x y : Fin d) :
    kronMap A δ (Pi.single (r, x) 1) (s, y) = A r s * δ x y := by
  simp only [kronMap_apply, Matrix.vecMul, dotProduct, Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single (r, x)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem kronMap_one :
    kronMap (1 : Matrix (Fin q) (Fin q) E) (1 : Matrix (Fin d) (Fin d) E) = 1 := by
  ext v x
  simp [kronMap_apply]

theorem kronMap_comp (A₁ A₂ : Matrix (Fin q) (Fin q) E) (δ₁ δ₂ : Matrix (Fin d) (Fin d) E) :
    (kronMap A₂ δ₂).comp (kronMap A₁ δ₁) = kronMap (A₁ * A₂) (δ₁ * δ₂) := by
  ext v x
  simp only [LinearMap.comp_apply, kronMap_apply, Matrix.vecMul_vecMul,
    Matrix.mul_kronecker_mul]

/-- The row-endomorphism algebra homomorphism `M_q(E) → RowEnd E (Fin q × Fin d → E)`
sending `A ↦ op (kronMap A 1)`. -/
def kronLeft (q d : ℕ) (E : Type*) [Field E] :
    Matrix (Fin q) (Fin q) E →ₐ[E] RowEnd E (Fin q × Fin d → E) where
  toFun A := op (kronMap A 1)
  map_one' := unop_injective kronMap_one
  map_mul' A B := unop_injective (by
    change kronMap (A * B) 1 = (kronMap B 1).comp (kronMap A 1)
    rw [kronMap_comp, mul_one])
  map_zero' := unop_injective (by ext v x; simp [kronMap_apply])
  map_add' A B := unop_injective (by
    ext v x
    simp [kronMap_apply, Matrix.add_kronecker, Matrix.vecMul_add])
  commutes' c := unop_injective (by
    ext v ⟨r, x⟩
    simp [kronMap_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker,
      Matrix.vecMul_smul])

theorem kronLeft_injective (hd : 0 < d) : Function.Injective (kronLeft q d E) := by
  intro A B h
  have h' : kronMap A (1 : Matrix (Fin d) (Fin d) E) = kronMap B 1 := congrArg unop h
  ext r s
  have he := congrFun (LinearMap.congr_fun h' (Pi.single (r, ⟨0, hd⟩) 1)) (s, ⟨0, hd⟩)
  rw [kronMap_single, kronMap_single, Matrix.one_apply_eq, mul_one, mul_one] at he
  exact he

/-- Any `E`-linear endomorphism of `Fin q × Fin d → E` commuting with `M_q(E) ⊗ 1_d`
is of the form `1_q ⊗ δ` for a unique `δ : M_d(E)`. -/
theorem commutant_kronLeft (hq : 0 < q) (f : End E (Fin q × Fin d → E))
    (hcomm : ∀ A : Matrix (Fin q) (Fin q) E, f.comp (kronMap A 1) = (kronMap A 1).comp f) :
    ∃! δ : Matrix (Fin d) (Fin d) E, f = kronMap 1 δ := by
  let r₀ : Fin q := ⟨0, hq⟩
  let δ : Matrix (Fin d) (Fin d) E := Matrix.of fun x y => f (Pi.single (r₀, x) 1) (r₀, y)
  have hsingle (r : Fin q) (x : Fin d) :
      Pi.single (r, x) (1 : E) = kronMap (Matrix.single r₀ r 1) 1 (Pi.single (r₀, x) 1) := by
    ext ⟨s, y⟩
    rw [kronMap_single]
    by_cases hsr : r = s <;> by_cases hxy : x = y <;>
      simp [Matrix.one_apply, hsr, hxy, eq_comm]
  have hf : f = kronMap 1 δ := by
    apply LinearMap.ext
    intro v
    have hv : v = ∑ p : Fin q × Fin d, v p • Pi.single p 1 := by
      ext p
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ⟨r, x⟩ _ => ?_
    rw [map_smul, map_smul]
    congr 1
    ext ⟨s, y⟩
    rw [kronMap_single, hsingle r x]
    have hc := LinearMap.congr_fun (hcomm (Matrix.single r₀ r 1)) (Pi.single (r₀, x) 1)
    simp only [LinearMap.comp_apply] at hc
    rw [hc]
    simp only [kronMap_apply, Matrix.vecMul, dotProduct, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single (r₀, y)]
    · by_cases hsr : r = s
      · subst hsr
        simp [δ]
      · simp [hsr]
    · intro ⟨r', y'⟩ _ hne
      by_cases hr' : r₀ = r'
      · subst hr'
        have hy : y' ≠ y := fun h => hne (by subst h; rfl)
        simp [Matrix.one_apply_ne hy]
      · simp [hr']
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨δ, hf, fun δ' hδ' => ?_⟩
  ext x y
  have he := congrFun (LinearMap.congr_fun (hf.symm.trans hδ') (Pi.single (r₀, x) 1)) (r₀, y)
  rw [kronMap_single, kronMap_single, Matrix.one_apply_eq, one_mul, one_mul] at he
  exact he.symm

/-- Scalar uniqueness of a Kronecker factorization when the first factors are units
and `δ₁ ≠ 0`. -/
theorem kron_scalar_unique (hq : 0 < q)
    {A₁ A₂ : (Matrix (Fin q) (Fin q) E)ˣ} {δ₁ δ₂ : Matrix (Fin d) (Fin d) E}
    (hδ₁ : δ₁ ≠ 0) (h : A₁.val ⊗ₖ δ₁ = A₂.val ⊗ₖ δ₂) :
    ∃ c : Eˣ, A₁.val = c.val • A₂.val ∧ δ₂ = c.val • δ₁ := by
  have h1 : (A₁ * A₂⁻¹).val ⊗ₖ δ₁ = (1 : Matrix (Fin q) (Fin q) E) ⊗ₖ δ₂ := by
    have hm := congrArg (fun M => M * ((A₂⁻¹).val ⊗ₖ (1 : Matrix (Fin d) (Fin d) E))) h
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one,
      ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one] at hm
    exact hm
  have hentry (r s : Fin q) (x y : Fin d) :
      (A₁ * A₂⁻¹).val r s * δ₁ x y = (1 : Matrix (Fin q) (Fin q) E) r s * δ₂ x y := by
    have := congrFun (congrFun h1 (r, x)) (s, y)
    simpa [Matrix.kroneckerMap_apply] using this
  have hex : ∃ x y, δ₁ x y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hδ₁ (Matrix.ext hall)
  obtain ⟨x₀, y₀, hxy₀⟩ := hex
  let r₀ : Fin q := ⟨0, hq⟩
  let c₀ : E := (A₁ * A₂⁻¹).val r₀ r₀
  have hdiag : ∀ r s : Fin q, (A₁ * A₂⁻¹).val r s = if r = s then c₀ else 0 := by
    intro r s
    by_cases hrs : r = s
    · subst hrs
      have e1 := hentry r r x₀ y₀
      have e2 := hentry r₀ r₀ x₀ y₀
      simp only [Matrix.one_apply_eq, one_mul] at e1 e2
      simpa [c₀] using mul_right_cancel₀ hxy₀ (e1.trans e2.symm)
    · have e1 := hentry r s x₀ y₀
      simp only [Matrix.one_apply_ne hrs, zero_mul] at e1
      have := mul_eq_zero.mp e1
      simpa [hrs] using this.resolve_right hxy₀
  have hAeq : (A₁ * A₂⁻¹).val = c₀ • (1 : Matrix (Fin q) (Fin q) E) := by
    ext r s
    simp [hdiag r s, Matrix.one_apply]
  have hc0 : c₀ ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hAeq
    have h01 : (0 : Matrix (Fin q) (Fin q) E) = 1 := by
      have := congrArg Units.val (mul_inv_cancel (A₁ * A₂⁻¹))
      rw [Units.val_mul, hAeq, zero_mul, Units.val_one] at this
      exact this
    have := congrFun (congrFun h01 r₀) r₀
    simp at this
  refine ⟨Units.mk0 c₀ hc0, ?_, ?_⟩
  · have hm := congrArg (· * A₂.val) hAeq
    simpa [Units.val_mul, mul_assoc, Units.inv_mul, Matrix.smul_mul] using hm
  · ext x y
    have e := hentry r₀ r₀ x y
    simpa [c₀, Matrix.one_apply_eq] using e.symm

/-- Any `E`-linear automorphism of `Fin q × Fin d → E` normalizing `M_q(E) ⊗ 1_d`
factors as `T ⊗ₖ δ` with both `T` and `δ` invertible. -/
theorem normalizer_kronLeft (hq : 0 < q)
    (S : (Fin q × Fin d → E) ≃ₗ[E] (Fin q × Fin d → E))
    (α : Matrix (Fin q) (Fin q) E ≃ₐ[E] Matrix (Fin q) (Fin q) E)
    (hconj : ∀ A v, S (kronMap (α A) 1 v) = kronMap A 1 (S v)) :
    ∃ (T : (Matrix (Fin q) (Fin q) E)ˣ) (δ : (Matrix (Fin d) (Fin d) E)ˣ),
      S.toLinearMap = kronMap T.val δ.val := by
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hsc : ∀ c : E, α.toRingEquiv (Matrix.scalar (Fin q) c) = Matrix.scalar (Fin q) c := by
    intro c
    change α (algebraMap E (Matrix (Fin q) (Fin q) E) c) = _
    exact α.commutes c
  obtain ⟨T, hT⟩ := GI.FiniteAlgebra.InnerMatrix.inner α.toRingEquiv hsc
  let I_d : Matrix (Fin d) (Fin d) E := 1
  let R : End E (Fin q × Fin d → E) := S.toLinearMap.comp (kronMap (T⁻¹).val I_d)
  have hRcomm : ∀ A : Matrix (Fin q) (Fin q) E, R.comp (kronMap A I_d) = (kronMap A I_d).comp R := by
    intro A
    apply LinearMap.ext
    intro u
    change S (kronMap (T⁻¹).val I_d (kronMap A I_d u)) =
      kronMap A I_d (S (kronMap (T⁻¹).val I_d u))
    have hmul : kronMap (T⁻¹).val I_d (kronMap A I_d u) =
        kronMap (α A) I_d (kronMap (T⁻¹).val I_d u) := by
      have h1 : (kronMap (T⁻¹).val I_d).comp (kronMap A I_d) = kronMap (A * (T⁻¹).val) I_d := by
        rw [kronMap_comp, mul_one]
      have h2 : (kronMap (α A) I_d).comp (kronMap (T⁻¹).val I_d) =
          kronMap ((T⁻¹).val * (α A)) I_d := by
        rw [kronMap_comp, mul_one]
      have h3 : (T⁻¹).val * (α A) = A * (T⁻¹).val := by
        change (T⁻¹).val * α.toRingEquiv A = A * (T⁻¹).val
        rw [hT A, ← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      exact LinearMap.congr_fun (h1.trans (by rw [← h3, ← h2])) u
    rw [hmul, hconj]
  obtain ⟨δ, hδ, _⟩ := commutant_kronLeft hq R hRcomm
  have hS : S.toLinearMap = kronMap T.val δ := by
    apply LinearMap.ext
    intro v
    have hv : kronMap (T⁻¹).val I_d (kronMap T.val I_d v) = v := by
      have h := LinearMap.congr_fun (kronMap_comp (E := E) T.val (T⁻¹).val I_d I_d) v
      simpa [I_d, ← Units.val_mul, kronMap_one] using h
    calc
      S.toLinearMap v = R (kronMap T.val I_d v) := by
        change S v = S (kronMap (T⁻¹).val I_d (kronMap T.val I_d v))
        rw [hv]
      _ = kronMap 1 δ (kronMap T.val I_d v) := by rw [hδ]
      _ = kronMap T.val δ v := by
        have h := LinearMap.congr_fun (kronMap_comp (E := E) T.val 1 I_d δ) v
        simpa [I_d, mul_one, one_mul] using h
  have hTinv : Function.Bijective (kronMap (T⁻¹).val I_d) := by
    refine ⟨Function.LeftInverse.injective (g := kronMap T.val I_d) fun v => ?_,
      Function.RightInverse.surjective (g := kronMap T.val I_d) fun v => ?_⟩
    · have h := LinearMap.congr_fun (kronMap_comp (E := E) (T⁻¹).val T.val I_d I_d) v
      simpa [I_d, ← Units.val_mul, kronMap_one] using h
    · have h := LinearMap.congr_fun (kronMap_comp (E := E) T.val (T⁻¹).val I_d I_d) v
      simpa [I_d, ← Units.val_mul, kronMap_one] using h
  have hRbij : Function.Bijective R := S.bijective.comp hTinv
  let Rinv : End E (Fin q × Fin d → E) := (LinearEquiv.ofBijective R hRbij).symm.toLinearMap
  have hRinv_comm : ∀ A : Matrix (Fin q) (Fin q) E,
      Rinv.comp (kronMap A I_d) = (kronMap A I_d).comp Rinv := by
    intro A
    apply LinearMap.ext
    intro v
    apply hRbij.injective
    have h1 : R (Rinv (kronMap A I_d v)) = kronMap A I_d v :=
      (LinearEquiv.ofBijective R hRbij).apply_symm_apply _
    have h2 : R (kronMap A I_d (Rinv v)) = kronMap A I_d (R (Rinv v)) :=
      LinearMap.congr_fun (hRcomm A) (Rinv v)
    have h3 : R (Rinv v) = v := (LinearEquiv.ofBijective R hRbij).apply_symm_apply v
    change R (Rinv (kronMap A I_d v)) = R (kronMap A I_d (Rinv v))
    rw [h1, h2, h3]
  obtain ⟨δ', hδ', _⟩ := commutant_kronLeft hq Rinv hRinv_comm
  have hδmul : δ * δ' = 1 := by
    have hc : Rinv.comp R = 1 := by
      apply LinearMap.ext
      intro v
      exact (LinearEquiv.ofBijective R hRbij).symm_apply_apply v
    rw [hδ, hδ', kronMap_comp, one_mul] at hc
    ext x y
    have he := congrFun (LinearMap.congr_fun hc (Pi.single (⟨0, hq⟩, x) 1)) (⟨0, hq⟩, y)
    rw [kronMap_single, Matrix.one_apply_eq, one_mul] at he
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using he
  have hδmul' : δ' * δ = 1 := by
    have hc : R.comp Rinv = 1 := by
      apply LinearMap.ext
      intro v
      exact (LinearEquiv.ofBijective R hRbij).apply_symm_apply v
    rw [hδ, hδ', kronMap_comp, one_mul] at hc
    ext x y
    have he := congrFun (LinearMap.congr_fun hc (Pi.single (⟨0, hq⟩, x) 1)) (⟨0, hq⟩, y)
    rw [kronMap_single, Matrix.one_apply_eq, one_mul] at he
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using he
  exact ⟨T, ⟨δ, δ', hδmul, hδmul'⟩, hS⟩

/-- Center field structure on `Subalgebra.center K B` for a simple `K`-algebra `B`. -/
@[instance_reducible]
def simpleCenterField {K B : Type*} [Field K] [Ring B] [Algebra K B] [IsSimpleRing B] :
    Field (Subalgebra.center K B) :=
  (show IsField (Subalgebra.center K B) from by
    have hf := IsSimpleRing.isField_center B
    refine ⟨⟨⟨1, Subalgebra.one_mem _⟩, ⟨0, Subalgebra.zero_mem _⟩,
      fun h => one_ne_zero (congrArg Subtype.val h)⟩,
      fun a b => Subtype.ext (a.property.comm b.val), fun {a} ha => ?_⟩
    have ha' : (⟨a.val, a.property⟩ : Subring.center B) ≠ 0 :=
      fun h => ha (Subtype.ext (congrArg Subtype.val h))
    obtain ⟨b, hb⟩ := hf.mul_inv_cancel ha'
    exact ⟨⟨b.val, b.property⟩, Subtype.ext (congrArg Subtype.val hb)⟩).toField

/-- Every finite simple `K`-algebra `B` is isomorphic over its center field
`E = Subalgebra.center K B` to a matrix algebra `Matrix (Fin q) (Fin q) E` with `0 < q`. -/
theorem simple_matrix_equiv {K B : Type*} [Field K] [Finite K] [Ring B] [Algebra K B]
    [Finite B] [IsSimpleRing B] :
    let E := Subalgebra.center K B
    let _ : Field E := simpleCenterField
    let _ : Algebra E B := E.val.toAlgebra' fun x y => x.property.comm y
    ∃ (q : ℕ), 0 < q ∧ Nonempty (B ≃ₐ[E] Matrix (Fin q) (Fin q) E) := by
  intro E hFieldE hAlgE
  let _ : Field E := hFieldE
  let _ : Algebra E B := hAlgE
  let _ : Finite E := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Module.Finite E B := Module.Finite.of_finite
  let _ : IsSemisimpleRing B :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr isArtinian_of_finite
  obtain ⟨n, D, d, hD, hA, _, hd, ⟨e⟩, _⟩ := GI.FiniteAlgebra.finite_blocks E B
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have hsub : Subsingleton (Π i : Fin 0, Matrix (Fin (d i)) (Fin (d i)) (D i)) := inferInstance
    have hsubB : Subsingleton B := e.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton B
  let i₀ : Fin n := ⟨0, hn⟩
  let _ : Field (D i₀) := hD i₀
  let _ : Algebra E (D i₀) := hA i₀
  let _ : NeZero (d i₀) := hd i₀
  let proj : B →ₐ[E] Matrix (Fin (d i₀)) (Fin (d i₀)) (D i₀) :=
    (Pi.evalAlgHom E (fun i => Matrix (Fin (d i)) (Fin (d i)) (D i)) i₀).comp e.toAlgHom
  have hproj_surj : Function.Surjective proj :=
    (Function.surjective_eval i₀).comp e.surjective
  have hq : 0 < d i₀ := Nat.pos_of_ne_zero (NeZero.ne (d i₀))
  have hmat_nontriv : Nontrivial (Matrix (Fin (d i₀)) (Fin (d i₀)) (D i₀)) := by
    refine ⟨1, 0, fun h => ?_⟩
    have := congrFun (congrFun h ⟨0, hq⟩) ⟨0, hq⟩
    simp at this
  have hproj_inj : Function.Injective proj := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let I : TwoSidedIdeal B := TwoSidedIdeal.mk' {a : B | proj a = 0} (map_zero proj)
      (fun ha hb => by change proj (_ + _) = 0; rw [map_add, ha, hb, add_zero])
      (fun ha => by change proj (-_) = 0; rw [map_neg, ha, neg_zero])
      (fun {_ _} hb => by change proj (_ * _) = 0; rw [map_mul, hb, mul_zero])
      (fun {_ _} ha => by change proj (_ * _) = 0; rw [map_mul, ha, zero_mul])
    have hm (a : B) : a ∈ I ↔ proj a = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
    rcases eq_bot_or_eq_top I with hbot | htop
    · have hmem : x ∈ I := (hm x).mpr hx
      rw [hbot, TwoSidedIdeal.mem_bot] at hmem
      exact hmem
    · have h1 : proj 1 = 0 := (hm 1).mp (htop.symm ▸ TwoSidedIdeal.mem_top B)
      rw [map_one] at h1
      exact absurd h1 one_ne_zero
  let e₁ : B ≃ₐ[E] Matrix (Fin (d i₀)) (Fin (d i₀)) (D i₀) :=
    AlgEquiv.ofBijective proj ⟨hproj_inj, hproj_surj⟩
  have hED_bij : Function.Bijective (Algebra.ofId E (D i₀)) := by
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · by_contra hne
      have hsub : algebraMap E (D i₀) (a - b) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hab
      have h1 : algebraMap E (D i₀) ((a - b) * (a - b)⁻¹) = 1 := by
        rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one]
      rw [map_mul, hsub, zero_mul] at h1
      exact zero_ne_one h1
    let M : Matrix (Fin (d i₀)) (Fin (d i₀)) (D i₀) := Matrix.scalar (Fin (d i₀)) c
    have hMcent : M ∈ Set.center (Matrix (Fin (d i₀)) (Fin (d i₀)) (D i₀)) := by
      rw [Matrix.center_eq_range]
      exact ⟨c, rfl⟩
    let x : B := e₁.symm M
    have hxcent : x ∈ E := by
      rw [Subalgebra.mem_center_iff]
      intro y
      apply e₁.injective
      rw [map_mul, map_mul, e₁.apply_symm_apply]
      exact ((Set.mem_center_iff.mp hMcent).comm (e₁ y)).symm
    refine ⟨⟨x, hxcent⟩, ?_⟩
    have heq : e₁ (algebraMap E B ⟨x, hxcent⟩) = M := by
      change e₁ x = M
      exact e₁.apply_symm_apply M
    rw [e₁.commutes] at heq
    have h00 := congrFun (congrFun heq ⟨0, hq⟩) ⟨0, hq⟩
    simpa [M, Matrix.scalar_apply, Algebra.algebraMap_eq_smul_one] using h00
  let eD : D i₀ ≃ₐ[E] E := (AlgEquiv.ofBijective (Algebra.ofId E (D i₀)) hED_bij).symm
  let eMat : Matrix (Fin (d i₀)) (Fin (d i₀)) (D i₀) ≃ₐ[E]
      Matrix (Fin (d i₀)) (Fin (d i₀)) E :=
    AlgEquiv.ofRingEquiv (f := eD.toRingEquiv.mapMatrix) fun r => by
      ext a b
      rw [RingEquiv.mapMatrix_apply, Matrix.map_apply]
      by_cases hab : a = b
      · subst hab
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_eq]
      · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hab]
  exact ⟨d i₀, hq, ⟨e₁.trans eMat⟩⟩

end KroneckerMatrix

end GI.Auxiliary.SingleExponential.Components.Synchronization
