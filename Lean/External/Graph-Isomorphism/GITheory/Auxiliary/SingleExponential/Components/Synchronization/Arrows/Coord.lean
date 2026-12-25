module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Summand

@[expose] public section

/-!
# Arrow conversion, semisimple case: matrix coordinates on one summand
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

section SemisimpleCase

variable {F G I Z : Type} [Field F] [Group G] [Finite F]
variable {B : CenterData F G I} {σ : RightAction G Z} {c : Z → I}
variable (L : LinearLeaves B σ c)

section SummandCoord

local instance instSubFinite' (z : Z) : Finite (L.sub z) :=
  Finite.of_injective Subtype.val Subtype.val_injective

local instance (p : PairIdx L) : Ring (CornerAlg L p) := cornerAlgRing L p
local instance (p : PairIdx L) : Finite (CornerAlg L p) := cornerAlgFinite L p
local instance (p : PairIdx L) : Finite (CenterField L p) := centerFieldFinite L p
local instance (p : PairIdx L) : AddCommGroup (SummandSub L p) := summandAddCommGroup L p
local instance (p : PairIdx L) : Module (B.K (c p.1)) (SummandSub L p) := summandModuleK L p
local instance (p : PairIdx L) : Finite (SummandSub L p) := summandFinite L p


section SemisimpleOrbit

variable [∀ z, IsSemisimpleRing (L.sub z)]

@[instance_reducible]
def centerFieldInst (p : PairIdx L) : Field (CenterField L p) :=
  simpleCenterField (K := B.K (c p.1)) (B := Corner p.2)

local instance (p : PairIdx L) : Field (CenterField L p) := centerFieldInst L p

@[instance_reducible]
def centerFieldAlgK (p : PairIdx L) : Algebra (B.K (c p.1)) (CenterField L p) :=
  Subalgebra.algebra (Subalgebra.center (B.K (c p.1)) (Corner p.2))

local instance (p : PairIdx L) : Algebra (B.K (c p.1)) (CenterField L p) := centerFieldAlgK L p

@[instance_reducible]
def centerFieldAlgF (p : PairIdx L) : Algebra F (CenterField L p) :=
  Algebra.compHom (CenterField L p) (algebraMap F (B.K (c p.1)))

local instance (p : PairIdx L) : Algebra F (CenterField L p) := centerFieldAlgF L p

@[instance_reducible]
def cornerAlgAlgebraE (p : PairIdx L) : Algebra (CenterField L p) (CornerAlg L p) :=
  (Subalgebra.center (B.K (c p.1)) (Corner p.2)).val.toAlgebra' fun x y => x.property.comm y

local instance (p : PairIdx L) : Algebra (CenterField L p) (CornerAlg L p) := cornerAlgAlgebraE L p

@[instance_reducible]
def summandModuleE (p : PairIdx L) : Module (CenterField L p) (SummandSub L p) where
  smul x v := cornerAct L p x.val v
  one_smul v := cornerAct_one L p v
  mul_smul x y v := by
    apply Subtype.ext
    have hxy : (x.val : Corner p.2) * y.val = y.val * x.val :=
      (Subalgebra.mem_center_iff.mp x.property y.val).symm
    exact LinearMap.congr_fun (congrArg (fun c : Corner p.2 => c.val.val.unop) hxy) v.val
  smul_zero _ := Subtype.ext (map_zero _)
  smul_add x v w := cornerAct_add_right L p x.val v w
  add_smul x y v := cornerAct_add_left L p x.val y.val v
  zero_smul v := cornerAct_zero_left L p v

local instance (p : PairIdx L) : Module (CenterField L p) (SummandSub L p) := summandModuleE L p

theorem summand_smul_K (p : PairIdx L) (r : B.K (c p.1)) (v : SummandSub L p) :
    (algebraMap (B.K (c p.1)) (CenterField L p) r) • v = r • v := by
  apply Subtype.ext
  change (algebraMap (B.K (c p.1)) (B.CornerRing (c p.1)) r * p.2.val.val).unop v.val = r • v.val
  change p.2.val.val.unop (r • v.val) = r • v.val
  rw [map_smul, (mem_summandSub_iff L p v.val).mp v.property]

/-- Helper: `CornerAlg L p` acts `CenterField L p`-linearly on `SummandSub L p`. -/
def cornerLin (p : PairIdx L) (b : CornerAlg L p) :
    End (CenterField L p) (SummandSub L p) where
  toFun := cornerAct L p b
  map_add' := cornerAct_add_right L p b
  map_smul' x v := by
    apply Subtype.ext
    have hcomm : (x.val : Corner p.2) * (show Corner p.2 from b) =
        (show Corner p.2 from b) * x.val :=
      (Subalgebra.mem_center_iff.mp x.property b).symm
    exact LinearMap.congr_fun (congrArg (fun c : Corner p.2 => c.val.val.unop) hcomm) v.val

theorem eMat_mul {p : PairIdx L} {q : ℕ}
    (φ : CornerAlg L p ≃ₐ[CenterField L p] Matrix (Fin q) (Fin q) (CenterField L p))
    (r s s' t : Fin q) :
    φ.symm (Matrix.single r s 1) * φ.symm (Matrix.single s' t 1) =
      if s = s' then φ.symm (Matrix.single r t 1) else 0 := by
  apply φ.injective
  rw [map_mul]
  simp only [AlgEquiv.apply_symm_apply]
  by_cases hss : s = s'
  · subst hss
    simp only [↓reduceIte]
    ext a b
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single s]
    · by_cases hra : r = a <;> by_cases htb : t = b <;> simp [hra, htb]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ s) h
  · simp only [hss, ↓reduceIte, map_zero]
    ext a b
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hks : k = s
    · subst hks; simp [Ne.symm hss]
    · simp [Ne.symm hks]

theorem eMat_sum {p : PairIdx L} {q : ℕ}
    (φ : CornerAlg L p ≃ₐ[CenterField L p] Matrix (Fin q) (Fin q) (CenterField L p)) :
    ∑ r : Fin q, φ.symm (Matrix.single r r 1) = 1 := by
  apply φ.injective
  rw [map_sum, map_one]
  ext a b
  simp only [AlgEquiv.apply_symm_apply, Matrix.sum_apply, Matrix.single, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b <;> simp [hab]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem eMat_triple {p : PairIdx L} {q : ℕ}
    (φ : CornerAlg L p ≃ₐ[CenterField L p] Matrix (Fin q) (Fin q) (CenterField L p))
    (z0 r₀ s : Fin q) (b : CornerAlg L p) :
    φ.symm (Matrix.single z0 r₀ 1) * b * φ.symm (Matrix.single s z0 1) =
      (φ b r₀ s) • φ.symm (Matrix.single z0 z0 1) := by
  apply φ.injective
  rw [map_mul, map_mul, map_smul]
  simp only [AlgEquiv.apply_symm_apply]
  ext i j
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hi : i = z0
  · subst i
    by_cases hj : j = z0
    · subst j
      simp only [and_self, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single s]
      · simp only [and_self, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ s) h
    · have hj' : ¬ z0 = j := fun h => hj h.symm
      simp only [hj', and_false, ↓reduceIte, mul_zero]
      apply Finset.sum_eq_zero
      intro k _
      simp
  · have hi' : ¬ z0 = i := fun h => hi h.symm
    simp [hi']

/-- Build the coordinate isomorphism `SummandSub L p ≃ₗ[E_p] (Fin q × Fin d → E_p)` under which
`b : CornerAlg L p` acts as `kronMap (φ b) 1`. -/
def buildCoord (p : PairIdx L) (q : ℕ) (hq : 0 < q)
    (φ : CornerAlg L p ≃ₐ[CenterField L p] Matrix (Fin q) (Fin q) (CenterField L p)) :
    Σ' (d : ℕ) (_ : 0 < d)
      (coord : SummandSub L p ≃ₗ[CenterField L p] (Fin q × Fin d → CenterField L p)),
      ∀ (b : CornerAlg L p) (v : SummandSub L p),
        coord (cornerAct L p b v) = kronMap (φ b) 1 (coord v) := by
  let eMat (r s : Fin q) : CornerAlg L p := φ.symm (Matrix.single r s 1)
  let z0 : Fin q := ⟨0, hq⟩
  let D : Submodule (CenterField L p) (SummandSub L p) :=
    LinearMap.range (cornerLin L p (eMat z0 z0))
  have hD_mem (v : SummandSub L p) : v ∈ D ↔ cornerAct L p (eMat z0 z0) v = v := by
    constructor
    · rintro ⟨w, rfl⟩
      change cornerAct L p (eMat z0 z0) (cornerAct L p (eMat z0 z0) w) = cornerAct L p (eMat z0 z0) w
      rw [← cornerAct_mul, eMat_mul L φ z0 z0 z0 z0]
      simp only [↓reduceIte]; rfl
    · intro hv; exact ⟨v, hv⟩
  have hD_nt : Nontrivial D := by
    have _ := summand_nontrivial L p
    obtain ⟨v, hv0⟩ := exists_ne (0 : SummandSub L p)
    have hvsum : ∑ r : Fin q, cornerAct L p (eMat r r) v = v := by
      rw [cornerAct_sum_left, eMat_sum L φ, cornerAct_one]
    have hex : ∃ r : Fin q, cornerAct L p (eMat r r) v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0
      rw [← hvsum]
      exact Finset.sum_eq_zero fun r _ => hall r
    obtain ⟨r, hr⟩ := hex
    let w : SummandSub L p := cornerAct L p (eMat r z0) v
    have hwD : w ∈ D := (hD_mem w).mpr (by
      change cornerAct L p (eMat z0 z0) (cornerAct L p (eMat r z0) v) = cornerAct L p (eMat r z0) v
      rw [← cornerAct_mul, eMat_mul L φ r z0 z0 z0]; simp only [↓reduceIte]; rfl)
    have hw0 : w ≠ 0 := by
      intro hz; apply hr
      have hback : cornerAct L p (eMat z0 r) w = cornerAct L p (eMat r r) v := by
        change cornerAct L p (eMat z0 r) (cornerAct L p (eMat r z0) v) = cornerAct L p (eMat r r) v
        rw [← cornerAct_mul, eMat_mul L φ r z0 z0 r]; simp only [↓reduceIte]; rfl
      rw [← hback, hz]
      exact Subtype.ext (map_zero _)
    exact ⟨⟨⟨w, hwD⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
  let d : ℕ := finrank (CenterField L p) D
  have hd : 0 < d := Module.finrank_pos
  let bD : Basis (Fin d) (CenterField L p) D := Module.finBasis (CenterField L p) D
  have hmemD (r : Fin q) (v : SummandSub L p) : cornerAct L p (eMat r z0) v ∈ D :=
    (hD_mem _).mpr (by
      rw [← cornerAct_mul, eMat_mul L φ r z0 z0 z0]; simp only [↓reduceIte]; rfl)
  let fwd (v : SummandSub L p) : Fin q × Fin d → CenterField L p :=
    fun ⟨r, x⟩ => bD.repr ⟨cornerAct L p (eMat r z0) v, hmemD r v⟩ x
  let bwd (w : Fin q × Fin d → CenterField L p) : SummandSub L p :=
    ∑ r : Fin q, ∑ x : Fin d, w (r, x) • cornerAct L p (eMat z0 r) (bD x).val
  have hleft : ∀ v : SummandSub L p, bwd (fwd v) = v := fun v => by
    have hinner (r : Fin q) :
        ∑ x : Fin d, fwd v (r, x) • cornerAct L p (eMat z0 r) (bD x).val =
          cornerAct L p (eMat r r) v := by
      have hlin : ∑ x : Fin d, fwd v (r, x) • cornerLin L p (eMat z0 r) (bD x).val =
          cornerLin L p (eMat z0 r) (∑ x : Fin d, fwd v (r, x) • (bD x).val) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => (map_smul _ _ _).symm
      change ∑ x : Fin d, fwd v (r, x) • cornerLin L p (eMat z0 r) (bD x).val = _
      rw [hlin]
      have hrepr : ∑ x : Fin d, fwd v (r, x) • (bD x).val = cornerAct L p (eMat r z0) v := by
        have hsum := congrArg Subtype.val (bD.sum_repr ⟨cornerAct L p (eMat r z0) v, hmemD r v⟩)
        refine Eq.trans ?_ hsum
        rw [Submodule.coe_sum]
        rfl
      rw [hrepr]
      change cornerAct L p (eMat z0 r) (cornerAct L p (eMat r z0) v) = cornerAct L p (eMat r r) v
      rw [← cornerAct_mul, eMat_mul L φ r z0 z0 r]; simp only [↓reduceIte]; rfl
    change ∑ r : Fin q, ∑ x : Fin d, fwd v (r, x) • cornerAct L p (eMat z0 r) (bD x).val = v
    simp_rw [hinner]
    rw [cornerAct_sum_left, eMat_sum L φ, cornerAct_one]
  have hright : ∀ w : Fin q × Fin d → CenterField L p, fwd (bwd w) = w := fun w => by
    funext ⟨s, y⟩
    have hcalc : cornerAct L p (eMat s z0) (bwd w) = ∑ x : Fin d, w (s, x) • (bD x).val := by
      change cornerLin L p (eMat s z0)
          (∑ r : Fin q, ∑ x : Fin d, w (r, x) • cornerAct L p (eMat z0 r) (bD x).val) = _
      rw [map_sum, Finset.sum_eq_single s]
      · rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul]; congr 1
        change cornerAct L p (eMat s z0) (cornerAct L p (eMat z0 s) (bD x).val) = (bD x).val
        rw [← cornerAct_mul, eMat_mul L φ z0 s s z0]; simp only [↓reduceIte]
        exact (hD_mem (bD x).val).mp (bD x).property
      · intro r _ hrs
        rw [map_sum]; apply Finset.sum_eq_zero; intro x _; rw [map_smul]
        have hz : cornerAct L p (eMat s z0) (cornerAct L p (eMat z0 r) (bD x).val) = 0 := by
          rw [← cornerAct_mul, eMat_mul L φ z0 r s z0]; simp only [hrs, ↓reduceIte]
          exact cornerAct_zero_left L p _
        change w (r, x) • cornerAct L p (eMat s z0) (cornerAct L p (eMat z0 r) (bD x).val) = 0
        rw [hz, smul_zero]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    have hsub : (⟨cornerAct L p (eMat s z0) (bwd w), hmemD s (bwd w)⟩ : D) =
        ∑ x : Fin d, w (s, x) • bD x := Subtype.ext (by simpa using hcalc)
    change bD.repr _ y = w (s, y)
    rw [hsub, map_sum]
    simp [Basis.repr_self, Finsupp.single_apply]
  let coord : SummandSub L p ≃ₗ[CenterField L p] (Fin q × Fin d → CenterField L p) := {
    toFun := fwd
    invFun := bwd
    left_inv := hleft
    right_inv := hright
    map_add' := fun v₁ v₂ => by
      funext ⟨r, x⟩
      have ha : (⟨cornerAct L p (eMat r z0) (v₁ + v₂), hmemD r (v₁ + v₂)⟩ : D) =
          ⟨cornerAct L p (eMat r z0) v₁, hmemD r v₁⟩ +
          ⟨cornerAct L p (eMat r z0) v₂, hmemD r v₂⟩ :=
        Subtype.ext (cornerAct_add_right L p (eMat r z0) v₁ v₂)
      change bD.repr _ x = _; rw [ha, map_add]; rfl
    map_smul' := fun c v => by
      funext ⟨r, x⟩
      have hs : (⟨cornerAct L p (eMat r z0) (c • v), hmemD r (c • v)⟩ : D) =
          c • ⟨cornerAct L p (eMat r z0) v, hmemD r v⟩ :=
        Subtype.ext (map_smul (cornerLin L p (eMat r z0)) c v)
      change bD.repr _ x = _; rw [hs, map_smul]; rfl }
  have hact : ∀ (b : CornerAlg L p) (v : SummandSub L p),
      coord (cornerAct L p b v) = kronMap (φ b) 1 (coord v) := by
    intro b v
    have hsingle : ∀ (r₀ : Fin q) (x₀ : Fin d),
        coord (cornerAct L p b (coord.symm (Pi.single (r₀, x₀) (1 : CenterField L p)))) =
          kronMap (φ b) 1 (Pi.single (r₀, x₀) (1 : CenterField L p)) := by
      intro r₀ x₀
      have hsymm : coord.symm (Pi.single (r₀, x₀) (1 : CenterField L p)) =
          cornerAct L p (eMat z0 r₀) (bD x₀).val := by
        change ∑ r : Fin q, ∑ x : Fin d,
            ((Pi.single (r₀, x₀) (1 : CenterField L p) : Fin q × Fin d → CenterField L p) (r, x)) •
            cornerAct L p (eMat z0 r) (bD x).val = _
        rw [Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_single x₀]
          · simp [Pi.single_eq_same]
          · intro x _ hx
            have hne : (r₀, x) ≠ (r₀, x₀) := fun h => hx (Prod.mk.inj h).2
            simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ x₀) h
        · intro r _ hr
          apply Finset.sum_eq_zero; intro x _
          have hne : (r, x) ≠ (r₀, x₀) := fun h => hr (Prod.mk.inj h).1
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      funext ⟨s, y⟩
      rw [hsymm, kronMap_single]
      have heval : cornerAct L p (eMat s z0)
          (cornerAct L p b (cornerAct L p (eMat z0 r₀) (bD x₀).val)) =
          (φ b r₀ s) • (bD x₀).val := by
        rw [← cornerAct_mul, ← cornerAct_mul, ← mul_assoc, eMat_triple L φ z0 r₀ s b]
        change cornerAct L p ((algebraMap (CenterField L p) (CornerAlg L p) (φ b r₀ s)) *
            eMat z0 z0) (bD x₀).val = _
        rw [cornerAct_mul]
        have hfix : cornerAct L p (eMat z0 z0) (bD x₀).val = (bD x₀).val :=
          (hD_mem (bD x₀).val).mp (bD x₀).property
        change cornerLin L p (eMat z0 z0) (φ b r₀ s • (bD x₀).val) = _
        rw [map_smul]
        exact congrArg (φ b r₀ s • ·) hfix
      have hsub : (⟨cornerAct L p (eMat s z0)
          (cornerAct L p b (cornerAct L p (eMat z0 r₀) (bD x₀).val)), hmemD s _⟩ : D) =
          (φ b r₀ s) • bD x₀ := Subtype.ext heval
      change bD.repr _ y = φ b r₀ s * (1 : Matrix (Fin d) (Fin d) (CenterField L p)) x₀ y
      rw [hsub, map_smul, Basis.repr_self]
      simp [Matrix.one_apply, Finsupp.single_apply]
    have hv : coord v = ∑ i : Fin q × Fin d, coord v i • Pi.single i (1 : CenterField L p) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    have hv' : v = ∑ i : Fin q × Fin d, coord v i • coord.symm (Pi.single i (1 : CenterField L p)) := by
      apply coord.injective; rw [map_sum]
      simp_rw [map_smul, coord.apply_symm_apply]; exact hv
    conv_lhs => rw [hv']
    change coord (cornerLin L p b
      (∑ i : Fin q × Fin d, coord v i • coord.symm (Pi.single i (1 : CenterField L p)))) = _
    rw [map_sum, map_sum]
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun ⟨r₀, x₀⟩ _ => ?_
    rw [map_smul, map_smul, map_smul]
    exact congrArg (coord v (r₀, x₀) • ·) (hsingle r₀ x₀)
  exact ⟨d, hd, coord, hact⟩

end SemisimpleOrbit

end SummandCoord

end SemisimpleCase

end GI.Auxiliary.SingleExponential.Components.Synchronization
