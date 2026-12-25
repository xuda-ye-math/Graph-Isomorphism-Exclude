module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Cell
public import GIMachine.Auxiliary.SingleExponential.Components.Plane
public import GIMachine.Auxiliary.SingleExponential.Components.Schedule
public import GIReduce.Position.Batches.Canonical
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Packaging the block-matrix cell comparison as a machine `Plane`

Given a `CellInput`, an explicit enumeration of the arrivals `I.Opt`, and
explicit bases of the one-sided ideal `SideSpace` at `v` and the corners at
`v` and `w₀`, we construct a `ZMod p`-algebra equivalence from `I.Alg` to
`Matrix (Fin ((1 + r) * d₀)) (Fin ((1 + r) * d₀)) (ZMod p)` (using transpose
in the right-hand `RowEnd` case so both hands share standard matrix
multiplication). Pulling back the standard matrix-unit basis yields explicit
`IndexedBasis`es for `I.Alg`, `spaceV`, `spaceU`, `spaceL`, `familyP.coeff`,
and `familyR.coeff`, assembling a `Components.Plane` on `I.K` (and on `G`
when `I.K = ⊤`).
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches
open GI.RAM.Auxiliary.SingleExponential.Components
open Endpoints Ideals Aggregate Module MulOpposite
open scoped Matrix

section SideMatrix

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W]

def rowEndMatrixEquiv {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {d₀ : ℕ}
    (b0 : Basis (Fin d₀) (ZMod p) M) :
    RowEnd (ZMod p) M ≃ₐ[ZMod p] Matrix (Fin d₀) (Fin d₀) (ZMod p) :=
  let eM : Module.End (ZMod p) M ≃ₐ[ZMod p] Matrix (Fin d₀) (Fin d₀) (ZMod p) :=
    LinearMap.toMatrixAlgEquiv b0
  { toFun := fun T => (eM T.unop)ᵀ
    invFun := fun A => op (eM.symm Aᵀ)
    left_inv := fun T => by
      change op (eM.symm ((eM T.unop)ᵀᵀ)) = T
      rw [Matrix.transpose_transpose, AlgEquiv.symm_apply_apply, op_unop]
    right_inv := fun A => by
      change (eM (eM.symm Aᵀ))ᵀ = A
      rw [AlgEquiv.apply_symm_apply, Matrix.transpose_transpose]
    map_mul' := fun T₁ T₂ => by
      change (eM (T₂.unop * T₁.unop))ᵀ = (eM T₁.unop)ᵀ * (eM T₂.unop)ᵀ
      rw [map_mul, Matrix.transpose_mul]
    map_add' := fun T₁ T₂ => by
      change (eM (T₁.unop + T₂.unop))ᵀ = (eM T₁.unop)ᵀ + (eM T₂.unop)ᵀ
      rw [map_add, Matrix.transpose_add]
    commutes' := fun r => by
      change (eM (algebraMap (ZMod p) _ r))ᵀ = algebraMap (ZMod p) _ r
      rw [AlgEquiv.commutes]
      ext i j
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, eq_comm] }

variable (P R : Family (ZMod p) G W)

/-- Underlying one-sided ideal `U₀` at vertex `v`. -/
def SideSpace (v : Vertex P R) : Submodule (ZMod p) W :=
  match v with
  | ⟨.right, e⟩ => columns P e
  | ⟨.left, f⟩ => rows R f

/-- Explicit `ZMod p`-algebra equivalence from `SideAlg` to square matrices
in a basis `b0` of `SideSpace P R v` (transposed on `.right` so both hands
obey standard matrix multiplication). -/
def sideMatrixEquiv {v : Vertex P R} {d₀ : ℕ}
    (b0 : Basis (Fin d₀) (ZMod p) (SideSpace P R v)) :
    SideAlg (ZMod p) P R v ≃ₐ[ZMod p] Matrix (Fin d₀) (Fin d₀) (ZMod p) := by
  rcases v with ⟨d, e⟩
  cases d
  · exact rowEndMatrixEquiv b0
  · exact LinearMap.toMatrixAlgEquiv b0

end SideMatrix

section CellPlane

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W}
    [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]
    (I : CellInput P R x y)

/-- Canonical bijection `Option (Fin r) ≃ Fin (1 + r)` sending `none ↦ 0` and `some l ↦ 1 + l`. -/
def optionFinEquiv (r : ℕ) : Option (Fin r) ≃ Fin (1 + r) where
  toFun
    | none => ⟨0, by omega⟩
    | some l => ⟨1 + l.val, by omega⟩
  invFun k :=
    if h : k.val = 0 then none
    else some ⟨k.val - 1, by omega⟩
  left_inv x := by
    cases x with
    | none => simp
    | some l => simp
  right_inv k := by
    by_cases h : k.val = 0
    · simp only [h, ↓reduceDIte]
      exact Fin.ext h.symm
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      change 1 + (k.val - 1) = k.val
      omega

/-- Block-coordinate bijection `Option I.Opt × Fin d₀ ≃ Fin ((1 + r) * d₀)`. -/
def blockEquiv {r d₀ : ℕ} (optE : Fin r ≃ I.Opt) :
    Option I.Opt × Fin d₀ ≃ Fin ((1 + r) * d₀) :=
  (((Equiv.optionCongr optE.symm).trans (optionFinEquiv r)).prodCongr (Equiv.refl (Fin d₀))).trans
    finProdFinEquiv

/-- Explicit `ZMod p`-algebra equivalence from `I.Alg` to standard square matrices. -/
def cellMatrixEquiv {r d₀ : ℕ} (optE : Fin r ≃ I.Opt)
    (b0 : Basis (Fin d₀) (ZMod p) (SideSpace P R I.v)) :
    I.Alg ≃ₐ[ZMod p] Matrix (Fin ((1 + r) * d₀)) (Fin ((1 + r) * d₀)) (ZMod p) :=
  let eB := blockEquiv I optE
  let eS := sideMatrixEquiv P R b0
  { toFun := fun M => Matrix.of fun r1 r2 =>
      eS (M (eB.symm r1).1 (eB.symm r2).1) (eB.symm r1).2 (eB.symm r2).2
    invFun := fun A => Matrix.of fun i j =>
      eS.symm (Matrix.of fun a b => A (eB (i, a)) (eB (j, b)))
    left_inv := fun M => by
      ext i j
      apply eS.injective
      simp only [Matrix.of_apply, AlgEquiv.apply_symm_apply]
      ext a b
      simp [eB]
    right_inv := fun A => by
      ext r1 r2
      simp only [Matrix.of_apply, AlgEquiv.apply_symm_apply]
      have h1 : eB ((eB.symm r1).1, (eB.symm r1).2) = r1 := eB.apply_symm_apply r1
      have h2 : eB ((eB.symm r2).1, (eB.symm r2).2) = r2 := eB.apply_symm_apply r2
      rw [h1, h2]
    map_mul' := fun M₁ M₂ => by
      ext r1 r2
      simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply]
      have hsum :
          ∑ c, ∑ j, eS (M₁ (eB.symm r1).1 c) (eB.symm r1).2 j *
            eS (M₂ c (eB.symm r2).1) j (eB.symm r2).2 =
          ∑ q : Option I.Opt × Fin d₀,
            eS (M₁ (eB.symm r1).1 q.1) (eB.symm r1).2 q.2 *
            eS (M₂ q.1 (eB.symm r2).1) q.2 (eB.symm r2).2 :=
        (Fintype.sum_prod_type (fun q : Option I.Opt × Fin d₀ =>
          eS (M₁ (eB.symm r1).1 q.1) (eB.symm r1).2 q.2 *
          eS (M₂ q.1 (eB.symm r2).1) q.2 (eB.symm r2).2)).symm
      rw [hsum]
      exact Fintype.sum_equiv eB _ _ (fun q => by simp)
    map_add' := fun M₁ M₂ => by
      ext r1 r2
      simp only [Matrix.of_apply, Matrix.add_apply, map_add]
    commutes' := fun c => by
      ext r1 r2
      simp only [Matrix.of_apply]
      have h1 : (algebraMap (ZMod p) I.Alg c) (eB.symm r1).1 (eB.symm r2).1 =
          if (eB.symm r1).1 = (eB.symm r2).1 then algebraMap (ZMod p) (SideAlg (ZMod p) P R I.v) c
          else 0 := by
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
      rw [h1]
      by_cases h1eq : (eB.symm r1).1 = (eB.symm r2).1
      · simp only [h1eq, ↓reduceIte, AlgEquiv.commutes]
        by_cases h2eq : (eB.symm r1).2 = (eB.symm r2).2
        · have hr : r1 = r2 := eB.symm.injective (Prod.ext h1eq h2eq)
          simp [Algebra.algebraMap_eq_smul_one, hr]
        · have hr : r1 ≠ r2 := fun h => h2eq (by rw [h])
          simp [Algebra.algebraMap_eq_smul_one, h2eq, hr]
      · have hr : r1 ≠ r2 := fun h => h1eq (by rw [h])
        simp [h1eq, hr, Algebra.algebraMap_eq_smul_one] }

/-- Coordinate linear equivalence `Matrix (Fin n) (Fin n) (ZMod p) ≃ₗ[ZMod p] (Fin (n * n) → ZMod p)`. -/
def matrixCoordsEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod p) ≃ₗ[ZMod p] (Fin (n * n) → ZMod p) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun f := Matrix.of fun i j => f (finProdFinEquiv (i, j))
  left_inv A := by
    ext i j
    simp [Matrix.of_apply]
  right_inv f := by
    funext k
    simp only [Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit matrix-unit basis of `I.Alg` indexed by `Fin (((1 + r) * d₀) * ((1 + r) * d₀))`. -/
def cellAmbientBasis {r d₀ : ℕ} (optE : Fin r ≃ I.Opt)
    (b0 : Basis (Fin d₀) (ZMod p) (SideSpace P R I.v)) :
    Basis (Fin (((1 + r) * d₀) * ((1 + r) * d₀))) (ZMod p) I.Alg :=
  (Pi.basisFun (ZMod p) (Fin (((1 + r) * d₀) * ((1 + r) * d₀)))).map
    ((cellMatrixEquiv I optE b0).toLinearEquiv.trans
      (matrixCoordsEquiv ((1 + r) * d₀))).symm

/-- Explicit matrix-unit `IndexedBasis` of `I.Alg` of size `((1 + r) * d₀) ^ 2`. -/
def cellAmbient {r d₀ : ℕ} (optE : Fin r ≃ I.Opt)
    (b0 : Basis (Fin d₀) (ZMod p) (SideSpace P R I.v)) :
    IndexedBasis (ZMod p) I.Alg :=
  ⟨((1 + r) * d₀) * ((1 + r) * d₀), cellAmbientBasis I optE b0⟩

theorem cellAmbientBasis_repr {r d₀ : ℕ} (optE : Fin r ≃ I.Opt)
    (b0 : Basis (Fin d₀) (ZMod p) (SideSpace P R I.v)) (M : I.Alg)
    (k : Fin (((1 + r) * d₀) * ((1 + r) * d₀))) :
    (cellAmbientBasis I optE b0).repr M k =
      cellMatrixEquiv I optE b0 M k.divNat k.modNat := by
  dsimp only [cellAmbientBasis]
  rw [Basis.map_repr]
  rfl

/-- Explicit basis of `I.spaceV` indexed by `Fin (r * dV)`. -/
def cellVBasisCore {r dV : ℕ} (optE : Fin r ≃ I.Opt)
    (cVB : Basis (Fin dV) (ZMod p) (Corner I.v.2)) :
    Basis (Fin (r * dV)) (ZMod p) I.spaceV :=
  let e1 : (I.Opt → Corner I.v.2) ≃ₗ[ZMod p] I.spaceV :=
    LinearEquiv.ofBijective
      (I.embedV.codRestrict I.spaceV fun f => ⟨f, rfl⟩)
      ⟨fun _ _ h => I.embedV_injective (congrArg Subtype.val h),
        fun ⟨_, f, hf⟩ => ⟨f, Subtype.ext hf⟩⟩
  let e2 : (Fin r → Corner I.v.2) ≃ₗ[ZMod p] (I.Opt → Corner I.v.2) :=
    LinearEquiv.funCongrLeft (ZMod p) (Corner I.v.2) optE.symm
  let bFun := Pi.basis (fun _ : Fin r => cVB)
  let eIdx : ((_ : Fin r) × Fin dV) ≃ Fin (r * dV) :=
    (Equiv.sigmaEquivProd (Fin r) (Fin dV)).trans finProdFinEquiv
  (bFun.reindex eIdx).map (e2.trans e1)

/-- Explicit `IndexedBasis` of `I.spaceV` of size `r * dV`. -/
def cellVBasis {r dV : ℕ} (optE : Fin r ≃ I.Opt)
    (cVB : Basis (Fin dV) (ZMod p) (Corner I.v.2)) :
    IndexedBasis (ZMod p) I.spaceV :=
  ⟨r * dV, cellVBasisCore I optE cVB⟩

theorem cellVBasisCore_apply {r dV : ℕ} (optE : Fin r ≃ I.Opt)
    (cVB : Basis (Fin dV) (ZMod p) (Corner I.v.2)) (k : Fin (r * dV)) :
    (cellVBasisCore I optE cVB k).val =
      I.embedV (fun l => if l = optE k.divNat then cVB k.modNat else 0) := by
  dsimp only [cellVBasisCore]
  simp only [Basis.map_apply, Basis.reindex_apply, LinearEquiv.trans_apply,
    LinearEquiv.funCongrLeft_apply]
  apply congrArg I.embedV
  funext l
  change Pi.basis (fun _ : Fin r => cVB) ⟨k.divNat, k.modNat⟩ (optE.symm l) = _
  rw [Pi.basis_apply, Pi.single_apply]
  by_cases h : optE.symm l = k.divNat
  · have hl : l = optE k.divNat := by rw [← h, optE.apply_symm_apply]
    simp [hl]
  · have hl : l ≠ optE k.divNat := fun e => h (by rw [e, optE.symm_apply_apply])
    simp [h, hl]

/-- Canonical `IndexedBasis` of `I.spaceU` in the ambient matrix-unit coordinates. -/
def cellUBasis {r d₀ : ℕ} (optE : Fin r ≃ I.Opt)
    (b0 : Basis (Fin d₀) (ZMod p) (SideSpace P R I.v)) :
    IndexedBasis (ZMod p) I.spaceU :=
  standardBasis (cellAmbientBasis I optE b0) I.spaceU

/-- Canonical `IndexedBasis` of `I.spaceL` in the ambient matrix-unit coordinates. -/
def cellLBasis {r d₀ : ℕ} (optE : Fin r ≃ I.Opt)
    (b0 : Basis (Fin d₀) (ZMod p) (SideSpace P R I.v)) :
    IndexedBasis (ZMod p) I.spaceL :=
  standardBasis (cellAmbientBasis I optE b0) I.spaceL

def unitEquivFin1 : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _

/-- Explicit basis of `I.familyP.coeff` of size `1 + dW` (`0 ↦ diagP 1 0`, `1 + t ↦ diagP 0 (cWB t)`). -/
def cellABasis {dW : ℕ} (cWB : Basis (Fin dW) (ZMod p) (Corner I.w₀.2)) :
    IndexedBasis (ZMod p) I.familyP.coeff :=
  let toP : (ZMod p × Corner I.w₀.2) →ₗ[ZMod p] I.familyP.coeff :=
    { toFun := fun x => ⟨I.diagP x.1 x.2, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x₁ x₂ => by
        apply Subtype.ext; ext i j
        cases i <;> cases j <;> simp [CellInput.diagP, Matrix.diagonal, map_add]
        split_ifs <;> simp
      map_smul' := fun c x => by
        apply Subtype.ext; ext i j
        change I.diagP (c * x.1) (c • x.2) i j = c • I.diagP x.1 x.2 i j
        cases i <;> cases j <;>
          simp [CellInput.diagP, Matrix.diagonal, map_mul, Algebra.smul_def] }
  have hbij : Function.Bijective toP := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ h
      have hM : I.diagP x₁.1 x₁.2 = I.diagP x₂.1 x₂.2 := congrArg Subtype.val h
      have h0 := congrFun (congrFun hM none) none
      simp only [CellInput.diagP, Matrix.diagonal_apply_eq] at h0
      have h1 : x₁.1 = x₂.1 := by
        by_contra hne
        have hsub : algebraMap (ZMod p) (SideAlg (ZMod p) P R I.v) (x₁.1 - x₂.1) = 0 := by
          rw [map_sub, h0, sub_self]
        obtain ⟨u, hu⟩ := (sub_ne_zero.mpr hne).isUnit
        have h10 : (1 : SideAlg (ZMod p) P R I.v) = 0 := by
          have := congrArg (algebraMap (ZMod p) (SideAlg (ZMod p) P R I.v) (u⁻¹).val * ·) hsub
          rw [← map_mul, ← hu, Units.inv_mul, map_one, mul_zero] at this
          exact this
        exact (sideAlg_nontrivial P R I.v).exists_pair_ne.elim fun a ⟨b, hab⟩ =>
          hab (by rw [← mul_one a, ← mul_one b, h10, mul_zero, mul_zero])
      obtain ⟨l₀⟩ := I.hne
      have h2 := congrFun (congrFun hM (some l₀)) (some l₀)
      simp only [CellInput.diagP, Matrix.diagonal_apply_eq] at h2
      have h2' : x₁.2 = x₂.2 :=
        (I.phi l₀).symm.injective (sideAct_injective P R I.v h2)
      exact Prod.ext h1 h2'
    · rintro ⟨_, lam, b, rfl⟩
      exact ⟨(lam, b), rfl⟩
  let eqP : (ZMod p × Corner I.w₀.2) ≃ₗ[ZMod p] I.familyP.coeff :=
    LinearEquiv.ofBijective toP hbij
  let bProd : Basis (Unit ⊕ Fin dW) (ZMod p) (ZMod p × Corner I.w₀.2) :=
    (Basis.singleton Unit (ZMod p)).prod cWB
  let eIdx : (Unit ⊕ Fin dW) ≃ Fin (1 + dW) :=
    (Equiv.sumCongr unitEquivFin1 (Equiv.refl (Fin dW))).trans finSumFinEquiv
  ⟨1 + dW, (bProd.reindex eIdx).map eqP⟩

/-- Explicit basis of `I.familyR.coeff` of size `dV + 1` (`t ↦ diagR (cVB t) 0`, `dV ↦ diagR 0 1`). -/
def cellBBasis {dV : ℕ} (cVB : Basis (Fin dV) (ZMod p) (Corner I.v.2)) :
    IndexedBasis (ZMod p) I.familyR.coeff :=
  let toR : (Corner I.v.2 × ZMod p) →ₗ[ZMod p] I.familyR.coeff :=
    { toFun := fun x => ⟨I.diagR x.1 x.2, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x₁ x₂ => by
        apply Subtype.ext; ext i j
        cases i <;> cases j <;> simp [CellInput.diagR, Matrix.diagonal, map_add]
        split_ifs <;> simp
      map_smul' := fun c x => by
        apply Subtype.ext; ext i j
        change I.diagR (c • x.1) (c * x.2) i j = c • I.diagR x.1 x.2 i j
        cases i <;> cases j <;>
          simp [CellInput.diagR, Matrix.diagonal, map_mul, Algebra.smul_def] }
  have hbij : Function.Bijective toR := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ h
      have hM : I.diagR x₁.1 x₁.2 = I.diagR x₂.1 x₂.2 := congrArg Subtype.val h
      have h1 := congrFun (congrFun hM none) none
      simp only [CellInput.diagR, Matrix.diagonal_apply_eq] at h1
      have h1' : x₁.1 = x₂.1 := sideAct_injective P R I.v h1
      obtain ⟨l₀⟩ := I.hne
      have h2 := congrFun (congrFun hM (some l₀)) (some l₀)
      simp only [CellInput.diagR, Matrix.diagonal_apply_eq] at h2
      have h2' : x₁.2 = x₂.2 := by
        by_contra hne
        have hsub : algebraMap (ZMod p) (SideAlg (ZMod p) P R I.v) (x₁.2 - x₂.2) = 0 := by
          rw [map_sub, h2, sub_self]
        obtain ⟨u, hu⟩ := (sub_ne_zero.mpr hne).isUnit
        have h10 : (1 : SideAlg (ZMod p) P R I.v) = 0 := by
          have := congrArg (algebraMap (ZMod p) (SideAlg (ZMod p) P R I.v) (u⁻¹).val * ·) hsub
          rw [← map_mul, ← hu, Units.inv_mul, map_one, mul_zero] at this
          exact this
        exact (sideAlg_nontrivial P R I.v).exists_pair_ne.elim fun a ⟨b, hab⟩ =>
          hab (by rw [← mul_one a, ← mul_one b, h10, mul_zero, mul_zero])
      exact Prod.ext h1' h2'
    · rintro ⟨_, a, mu, rfl⟩
      exact ⟨(a, mu), rfl⟩
  let eqR : (Corner I.v.2 × ZMod p) ≃ₗ[ZMod p] I.familyR.coeff :=
    LinearEquiv.ofBijective toR hbij
  let bProd : Basis (Fin dV ⊕ Unit) (ZMod p) (Corner I.v.2 × ZMod p) :=
    cVB.prod (Basis.singleton Unit (ZMod p))
  let eIdx : (Fin dV ⊕ Unit) ≃ Fin (dV + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin dV)) unitEquivFin1).trans finSumFinEquiv
  ⟨dV + 1, (bProd.reindex eIdx).map eqR⟩

/-- Machine `Plane p I.K` assembled directly from `CellInput` and explicit bases. -/
def cellPlane {r d₀ dV dW : ℕ} (optE : Fin r ≃ I.Opt)
    (b0 : Basis (Fin d₀) (ZMod p) (SideSpace P R I.v))
    (cVB : Basis (Fin dV) (ZMod p) (Corner I.v.2))
    (cWB : Basis (Fin dW) (ZMod p) (Corner I.w₀.2))
    (h₀ : G) : Plane p I.K where
  W := I.Alg
  P := I.familyP
  R := I.familyR
  V := I.spaceV
  U := I.spaceU
  L := I.spaceL
  fixed := I.fixed
  simpleRight := I.simpleRight
  simpleLeft := I.simpleLeft
  x := I.elemX
  y := I.elemY h₀
  ambient := cellAmbient I optE b0
  vBasis := cellVBasis I optE cVB
  uBasis := cellUBasis I optE b0
  lBasis := cellLBasis I optE b0
  aBasis := cellABasis I cWB
  bBasis := cellBBasis I cVB
  positive := by
    change 0 < r * dV
    have hr : 0 < r := by
      obtain ⟨l₀⟩ := I.hne
      exact Nat.pos_of_ne_zero fun h => by
        have := (optE.symm l₀).isLt; omega
    have hdV : 0 < dV := by
      have hfin : dV = finrank (ZMod p) (Corner I.v.2) := by
        rw [finrank_eq_card_basis cVB, Fintype.card_fin]
      rw [hfin]
      exact Module.finrank_pos
    exact Nat.mul_pos hr hdV

theorem cellPlane_goal {r d₀ dV dW : ℕ} (optE : Fin r ≃ I.Opt)
    (b0 : Basis (Fin d₀) (ZMod p) (SideSpace P R I.v))
    (cVB : Basis (Fin dV) (ZMod p) (Corner I.v.2))
    (cWB : Basis (Fin dW) (ZMod p) (Corner I.w₀.2))
    (h₀ : G) (k : I.K) :
    k ∈ (cellPlane I optE b0 cVB cWB h₀).goal ↔
      k.val * h₀ ∈ I.D.pairSolutions I.n I.v I.w₀ true :=
  I.solutions_iff h₀ k

theorem cellPlane_dimension {r d₀ dV dW : ℕ} (optE : Fin r ≃ I.Opt)
    (b0 : Basis (Fin d₀) (ZMod p) (SideSpace P R I.v))
    (cVB : Basis (Fin dV) (ZMod p) (Corner I.v.2))
    (cWB : Basis (Fin dW) (ZMod p) (Corner I.w₀.2))
    (h₀ : G) :
    (cellPlane I optE b0 cVB cWB h₀).dimension =
      Nat.card I.Opt * finrank (ZMod p) (Corner I.v.2) := by
  change r * dV = _
  have hr : r = Nat.card I.Opt := by
    rw [← Nat.card_fin r]
    exact Nat.card_congr optE
  have hd : dV = finrank (ZMod p) (Corner I.v.2) := by
    rw [finrank_eq_card_basis cVB, Fintype.card_fin]
  rw [hr, hd]

theorem cellPlane_ambient_eq {r d₀ dV dW : ℕ} (optE : Fin r ≃ I.Opt)
    (b0 : Basis (Fin d₀) (ZMod p) (SideSpace P R I.v))
    (cVB : Basis (Fin dV) (ZMod p) (Corner I.v.2))
    (cWB : Basis (Fin dW) (ZMod p) (Corner I.w₀.2))
    (h₀ : G) :
    (cellPlane I optE b0 cVB cWB h₀).ambient.1 = finrank (ZMod p) I.Alg := by
  rw [finrank_eq_card_basis (cellAmbient I optE b0).2, Fintype.card_fin]
  rfl

theorem cellPlane_room {r d₀ dV dW m : ℕ} (optE : Fin r ≃ I.Opt)
    (b0 : Basis (Fin d₀) (ZMod p) (SideSpace P R I.v))
    (cVB : Basis (Fin dV) (ZMod p) (Corner I.v.2))
    (cWB : Basis (Fin dW) (ZMod p) (Corner I.w₀.2))
    (h₀ : G) (hm : 1 ≤ m)
    (hW : finrank (ZMod p) W ≤ m ^ 4)
    (hOpt : Nat.card I.Opt ≤ m - 1) :
    (cellPlane I optE b0 cVB cWB h₀).ambient.1 ≤ m ^ 12 := by
  rw [cellPlane_ambient_eq]
  exact (I.finrank_Alg_le hm hW hOpt).trans (Nat.pow_le_pow_right hm (by decide))

/-- Reindex a `Plane p I.K` along a group homomorphism `f : H →* I.K` (used with `H = G`
when `I.K = ⊤` for the `t = 1` `FixedCase`). -/
def Plane.reindex {H : Type} [Group H] (B : Plane p I.K) (f : H →* I.K) : Plane p H where
  W := B.W
  P := B.P.reindex f
  R := B.R.reindex f
  V := B.V
  U := B.U
  L := B.L
  fixed := B.fixed.reindex f
  simpleRight := B.simpleRight
  simpleLeft := B.simpleLeft
  x := B.x
  y := B.y
  ambient := B.ambient
  vBasis := B.vBasis
  uBasis := B.uBasis
  lBasis := B.lBasis
  aBasis := B.aBasis
  bBasis := B.bBasis
  positive := B.positive

theorem Plane.reindex_goal {H : Type} [Group H] (B : Plane p I.K) (f : H →* I.K) (h : H) :
    h ∈ (Plane.reindex I B f).goal ↔ f h ∈ B.goal :=
  GI.Auxiliary.SingleExponential.Components.reindex_iff
    B.P B.R B.x.val B.y.val f h

end CellPlane

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths
