module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Def

@[expose] public section

/-!
# Arrow conversion, nonzero Jacobson radical (PP 6·11 `lem::convert`, step 1)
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

/-! ## Section 4: Case 1 — Nonzero Jacobson radical (`lem::convert`, step 1) -/

section RadicalCase

variable {F G I Z : Type} [Field F] [Group G] [Finite F]
    {B : CenterData F G I} {σ : RightAction G Z} {c : Z → I}
    (L : LinearLeaves B σ c)

/-- The image of a two-sided ideal of `L.sub z` acting on `B.P (c z)`. -/
def idealImage (z : Z) (J : Ideal (L.sub z)) : Submodule (B.K (c z)) (B.P (c z)) :=
  ⨆ r : J, LinearMap.range r.val.val.unop

/-- The radical image `L_z = P(c z) · rad(C_z)`. -/
abbrev radImage (z : Z) : Submodule (B.K (c z)) (B.P (c z)) :=
  idealImage L z (Ring.jacobson (L.sub z))

theorem mem_idealImage_of_mem {z : Z} {J : Ideal (L.sub z)} {r : L.sub z} (hr : r ∈ J)
    (v : B.P (c z)) : r.val.unop v ∈ idealImage L z J :=
  Submodule.mem_iSup_of_mem ⟨r, hr⟩ ⟨v, rfl⟩

theorem idealImage_ne_bot {z : Z} {J : Ideal (L.sub z)} (hJ : J ≠ ⊥) :
    idealImage L z J ≠ ⊥ := by
  have hex : ∃ r ∈ J, r ≠ 0 := by
    by_contra h
    push Not at h
    exact hJ (eq_bot_iff.mpr fun r hr => h r hr)
  obtain ⟨r, hrJ, hr0⟩ := hex
  have hfun : r.val.unop ≠ 0 := fun h => hr0 (Subtype.ext (unop_injective h))
  have hv : ∃ v : B.P (c z), r.val.unop v ≠ 0 := by
    by_contra h
    push Not at h
    exact hfun (LinearMap.ext h)
  obtain ⟨v, hv⟩ := hv
  intro hbot
  have hmem := mem_idealImage_of_mem L hrJ v
  rw [hbot] at hmem
  exact hv hmem

theorem idealImage_mul_eq_top {z : Z} (J₁ J₂ : Ideal (L.sub z))
    (h₁ : idealImage L z J₁ = ⊤) (h₂ : idealImage L z J₂ = ⊤) :
    idealImage L z (J₁ * J₂) = ⊤ := by
  apply top_unique
  rw [← h₂]
  apply iSup_le
  rintro ⟨r₂, hr₂⟩
  rintro _ ⟨w, rfl⟩
  have hle : idealImage L z J₁ ≤ (idealImage L z (J₁ * J₂)).comap r₂.val.unop := by
    apply iSup_le
    rintro ⟨r₁, hr₁⟩
    rintro _ ⟨u, rfl⟩
    change r₂.val.unop (r₁.val.unop u) ∈ idealImage L z (J₁ * J₂)
    have hprod : (r₁ * r₂).val.unop u = r₂.val.unop (r₁.val.unop u) := rfl
    rw [← hprod]
    exact mem_idealImage_of_mem L (Ideal.mul_mem_mul hr₁ hr₂) u
  exact hle (h₁.ge trivial)

theorem radImage_ne_top (z : Z) : radImage L z ≠ ⊤ := by
  intro htop
  let J : Ideal (L.sub z) := Ring.jacobson (L.sub z)
  have hpow : ∀ k : ℕ, idealImage L z (J ^ (k + 1)) = ⊤ := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, Submodule.pow_one]
      exact htop
    | succ k ih =>
      rw [Submodule.pow_succ]
      exact idealImage_mul_eq_top L (J ^ (k + 1)) J ih htop
  let _ : Algebra F (L.sub z) := L.subAlgebraF z
  let _ : Finite (L.sub z) := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Module.Finite F (L.sub z) := Module.Finite.of_finite
  have hnil : J ^ (finrank F (L.sub z) + 1) = ⊥ := by
    have h0 : J ^ finrank F (L.sub z) = ⊥ := GI.FiniteAlgebra.jacobson_pow F (L.sub z)
    rw [Submodule.pow_succ, h0, Ideal.bot_mul]
  have hbot : idealImage L z (J ^ (finrank F (L.sub z) + 1)) = ⊥ := by
    rw [hnil]
    apply eq_bot_iff.mpr
    apply iSup_le
    rintro ⟨r, hr⟩
    have hr0 : r = 0 := hr
    subst hr0
    simp
  have hbt : (⊥ : Submodule (B.K (c z)) (B.P (c z))) = ⊤ := hbot.symm.trans (hpow _)
  have hpos := B.pos (c z)
  have hsub : Subsingleton (B.P (c z)) := by
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ (⊥ : Submodule (B.K (c z)) (B.P (c z))) := hbt ▸ trivial
    have hy : y ∈ (⊥ : Submodule (B.K (c z)) (B.P (c z))) := hbt ▸ trivial
    exact ((Submodule.mem_bot (B.K (c z))).mp hx).trans ((Submodule.mem_bot (B.K (c z))).mp hy).symm
  have hzero : finrank (B.K (c z)) (B.P (c z)) = 0 := Module.finrank_zero_of_subsingleton
  omega

/-- Ring equivalences preserve the Jacobson radical. -/
theorem ringEquiv_jacobson {A₁ A₂ : Type*} [Ring A₁] [Ring A₂] (e : A₁ ≃+* A₂) (x : A₁) :
    e x ∈ Ring.jacobson A₂ ↔ x ∈ Ring.jacobson A₁ :=
  ⟨fun h => by
    have h' := GI.Auxiliary.Residue.radical_image e.symm h
    simpa only [RingEquiv.symm_apply_apply] using h',
   fun h => GI.Auxiliary.Residue.radical_image e h⟩

/-- Radical nonvanishing is uniform across the transitive orbit `Z`. -/
theorem radical_ne_bot_all {z₀ : Z} (h₀ : Ring.jacobson (L.sub z₀) ≠ ⊥) (z : Z) :
    Ring.jacobson (L.sub z) ≠ ⊥ := by
  obtain ⟨e⟩ := L.sub_equiv_of_trans z₀ z
  intro hbot
  apply h₀
  apply eq_bot_iff.mpr
  intro x hx
  have hex : e x ∈ Ring.jacobson (L.sub z) := (ringEquiv_jacobson e x).mpr hx
  rw [hbot] at hex
  exact e.injective (hex.trans (map_zero e).symm)

/-- Any source witness `u ∈ L.leaves.S z g` maps `radImage z` into `radImage (σ.act z g)`. -/
theorem radImage_transport (z : Z) (g : G) (u : (B.CornerRing (c z))ˣ)
    (hu : u ∈ L.leaves.S z g) :
    ∀ v ∈ radImage L z, B.eval (L.leaves.step z g) u v ∈ radImage L (σ.act z g) := by
  let e_sub : L.sub (σ.act z g) ≃+* L.sub z :=
    { toFun := fun x => ⟨u.val * B.motion.pull (L.leaves.step z g) x.val * (u⁻¹).val, by
        have hx := (L.mem_sub_iff _ _).mp x.property
        have h1 := (L.leaves.normal z g x.val).mp hx
        have hu' : (u * (L.leaves.U z g)⁻¹).val ∈ L.leaves.K z := hu
        have hconj := (L.leaves.K z).mul_mem ((L.leaves.K z).mul_mem hu' h1)
          (Projection.inverse_mem (L.leaves.K z) hu')
        have hsimp : (u * (L.leaves.U z g)⁻¹).val *
            ((L.leaves.U z g).val * B.motion.pull (L.leaves.step z g) x.val *
              ((L.leaves.U z g)⁻¹).val) *
            ((u * (L.leaves.U z g)⁻¹)⁻¹).val =
            u.val * B.motion.pull (L.leaves.step z g) x.val * (u⁻¹).val := by
          simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc,
            Units.inv_mul_cancel_left]
        rw [hsimp] at hconj
        exact (L.mem_sub_iff z _).mpr hconj⟩
      invFun := fun y => ⟨(B.motion.pull (L.leaves.step z g)).symm ((u⁻¹).val * y.val * u.val), by
        have hy := (L.mem_sub_iff z _).mp y.property
        have hu' : (u * (L.leaves.U z g)⁻¹).val ∈ L.leaves.K z := hu
        have hconj := (L.leaves.K z).mul_mem
          ((L.leaves.K z).mul_mem (Projection.inverse_mem (L.leaves.K z) hu') hy) hu'
        have hsimp : ((u * (L.leaves.U z g)⁻¹)⁻¹).val * y.val * (u * (L.leaves.U z g)⁻¹).val =
            (L.leaves.U z g).val *
              B.motion.pull (L.leaves.step z g)
                ((B.motion.pull (L.leaves.step z g)).symm ((u⁻¹).val * y.val * u.val)) *
              ((L.leaves.U z g)⁻¹).val := by
          rw [(B.motion.pull (L.leaves.step z g)).apply_symm_apply]
          simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
        rw [hsimp] at hconj
        exact (L.mem_sub_iff _ _).mpr ((L.leaves.normal z g _).mpr hconj)⟩
      left_inv := fun x => Subtype.ext (by simp [mul_assoc])
      right_inv := fun y => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun x y => Subtype.ext (by simp [map_mul, mul_assoc])
      map_add' := fun x y => Subtype.ext (by simp [map_add, mul_add, add_mul]) }
  let S := B.eval (L.leaves.step z g) u
  let pre : Submodule (B.K (c z)) (B.P (c z)) := {
    carrier := {v | S v ∈ radImage L (σ.act z g)}
    add_mem' := fun {v w} hv hw => by
      change S (v + w) ∈ radImage L (σ.act z g)
      rw [map_add]
      exact (radImage L (σ.act z g)).add_mem hv hw
    zero_mem' := by
      change S 0 ∈ radImage L (σ.act z g)
      rw [map_zero]
      exact (radImage L (σ.act z g)).zero_mem
    smul_mem' := fun r {v} hv => by
      change S (r • v) ∈ radImage L (σ.act z g)
      rw [S.map_smul]
      exact (radImage L (σ.act z g)).smul_mem _ hv }
  have hle : radImage L z ≤ pre := by
    apply iSup_le
    rintro ⟨r, hr⟩
    rintro _ ⟨w, rfl⟩
    change S (r.val.unop w) ∈ radImage L (σ.act z g)
    let r' : L.sub (σ.act z g) := e_sub.symm r
    have hr' : r' ∈ Ring.jacobson (L.sub (σ.act z g)) := by
      rw [← ringEquiv_jacobson e_sub]
      simpa [r'] using hr
    have heq : S (r.val.unop w) = r'.val.unop (S w) := by
      have h1 : e_sub r' = r := e_sub.apply_symm_apply r
      have h2 : r.val = u.val * B.motion.pull (L.leaves.step z g) r'.val * (u⁻¹).val :=
        congrArg Subtype.val h1.symm
      rw [h2]
      exact B.eval_conj (L.leaves.step z g) u r'.val w
    rw [heq]
    exact mem_idealImage_of_mem L hr' _
  exact fun v hv => hle hv

/-- Any source witness `u ∈ L.leaves.S z g` maps `radImage z` onto `radImage (σ.act z g)`. -/
theorem radImage_transport_iff (z : Z) (g : G) (u : (B.CornerRing (c z))ˣ)
    (hu : u ∈ L.leaves.S z g) (x : B.P (c z)) :
    B.eval (L.leaves.step z g) u x ∈ radImage L (σ.act z g) ↔ x ∈ radImage L z := by
  constructor
  · intro hy
    obtain ⟨v, hv, hmul⟩ := L.leaves.inverse hu
    have hact : σ.act (σ.act z g) g⁻¹ = z := by
      rw [← σ.act_mul, mul_inv_cancel, σ.act_one]
    have h2 := radImage_transport L (σ.act z g) g⁻¹ v hv _ hy
    have hback : ∀ (z₁ : Z) (ez : z₁ = z) (e₁ : B.ρ.act (c (σ.act z g)) g⁻¹ = c z₁),
        B.eval e₁ v (B.eval (L.leaves.step z g) u x) ∈ radImage L z₁ → x ∈ radImage L z := by
      rintro z₁ rfl e₁ hmem
      have hmul' : B.motion.mul (L.leaves.step z₁ g) e₁ u v = B.motion.unit (c z₁) := by
        rw [B.motion.mul_end _ e₁ (L.leaves.step (σ.act z₁ g) g⁻¹)]
        exact hmul
      have h1 := (B.eval_mul (L.leaves.step z₁ g) e₁ u v x).symm
      rw [hmul'] at h1
      have h2' : ∀ {g' : G} (hg' : g' = 1) (e' : B.ρ.act (c z₁) g' = c z₁) (w : B.P (c z₁)),
          B.eval e' (B.motion.unit (c z₁)) w = w := by
        rintro _ rfl _ w
        exact B.eval_unit (c z₁) w
      rw [h2' (mul_inv_cancel g) _ x] at h1
      exact h1 ▸ hmem
    exact hback _ hact (L.leaves.step (σ.act z g) g⁻¹) h2
  · exact radImage_transport L z g u hu x

/-- Induced semilinear equivalence on the radical quotients for any source witness `u`. -/
def radQuotEquiv (z : Z) (g : G) (u : (B.CornerRing (c z))ˣ) (hu : u ∈ L.leaves.S z g) :
    SemilinearEquiv (B.γ (L.leaves.step z g)).toRingEquiv
      (B.P (c z) ⧸ radImage L z) (B.P (c (σ.act z g)) ⧸ radImage L (σ.act z g)) := by
  let S := B.eval (L.leaves.step z g) u
  have hf : ∀ x ∈ radImage L z, S x ∈ radImage L (σ.act z g) :=
    fun x hx => (radImage_transport_iff L z g u hu x).mpr hx
  have hg : ∀ y ∈ radImage L (σ.act z g), S.symm y ∈ radImage L z := fun y hy => by
    apply (radImage_transport_iff L z g u hu (S.symm y)).mp
    change S (S.symm y) ∈ radImage L (σ.act z g)
    simpa only [S.apply_symm_apply] using hy
  let fwd : (B.P (c z) ⧸ radImage L z) →+ (B.P (c (σ.act z g)) ⧸ radImage L (σ.act z g)) :=
    QuotientAddGroup.lift (radImage L z).toAddSubgroup
      ((QuotientAddGroup.mk' (radImage L (σ.act z g)).toAddSubgroup).comp S.toAddEquiv.toAddMonoidHom)
      (fun x hx => (QuotientAddGroup.eq_zero_iff _).mpr (hf x hx))
  let bwd : (B.P (c (σ.act z g)) ⧸ radImage L (σ.act z g)) →+ (B.P (c z) ⧸ radImage L z) :=
    QuotientAddGroup.lift (radImage L (σ.act z g)).toAddSubgroup
      ((QuotientAddGroup.mk' (radImage L z).toAddSubgroup).comp S.symm.toAddEquiv.toAddMonoidHom)
      (fun y hy => (QuotientAddGroup.eq_zero_iff _).mpr (hg y hy))
  refine {
    toAddEquiv := {
      toFun := fwd
      invFun := bwd
      left_inv := fun q => Quotient.inductionOn' q fun x => by
        change Submodule.Quotient.mk (S.symm (S x)) = Submodule.Quotient.mk x
        rw [S.symm_apply_apply]
      right_inv := fun q => Quotient.inductionOn' q fun y => by
        change Submodule.Quotient.mk (S (S.symm y)) = Submodule.Quotient.mk y
        rw [S.apply_symm_apply]
      map_add' := fwd.map_add }
    map_smul' := fun r q => Quotient.inductionOn' q fun x => by
      change Submodule.Quotient.mk (S (r • x)) = _
      rw [S.map_smul]
      rfl }

/-- Dimension of the quotient `P(c z) / radImage z` is constant on the transitive orbit `Z`. -/
theorem radQuot_finrank_eq (z w : Z) :
    finrank (B.K (c z)) (B.P (c z) ⧸ radImage L z) =
      finrank (B.K (c w)) (B.P (c w) ⧸ radImage L w) := by
  obtain ⟨g, rfl⟩ := L.trans z w
  let e := radQuotEquiv L z g (L.leaves.U z g) (L.leaves.base z g)
  have hcard : Nat.card (B.P (c z) ⧸ radImage L z) =
      Nat.card (B.P (c (σ.act z g)) ⧸ radImage L (σ.act z g)) :=
    Nat.card_congr e.toEquiv
  have hK : Nat.card (B.K (c z)) = Nat.card (B.K (c (σ.act z g))) :=
    Nat.card_congr (B.γ (L.leaves.step z g)).toEquiv
  have h1 : Nat.card (B.P (c z) ⧸ radImage L z) =
      Nat.card (B.K (c z)) ^ finrank (B.K (c z)) (B.P (c z) ⧸ radImage L z) :=
    Module.natCard_eq_pow_finrank (K := B.K (c z)) (V := B.P (c z) ⧸ radImage L z)
  have h2 : Nat.card (B.P (c (σ.act z g)) ⧸ radImage L (σ.act z g)) =
      Nat.card (B.K (c (σ.act z g))) ^
        finrank (B.K (c (σ.act z g))) (B.P (c (σ.act z g)) ⧸ radImage L (σ.act z g)) :=
    Module.natCard_eq_pow_finrank (K := B.K (c (σ.act z g)))
      (V := B.P (c (σ.act z g)) ⧸ radImage L (σ.act z g))
  rw [h1, h2, ← hK] at hcard
  have hgt : 1 < Nat.card (B.K (c z)) := Finite.one_lt_card
  exact Nat.pow_right_injective hgt hcard

/-- Case 1 of PP 6·11 `lem::convert`: when the Jacobson radical is nonzero, the quotient
arrows `P(c z) → P(c z) / radImage z` form a valid `ArrowSystem`. -/
def convertRadical [Fintype Z] [DecidableEq Z] {z₀ : Z}
    (h₀ : Ring.jacobson (L.sub z₀) ≠ ⊥) : ArrowSystem B L := by
  let Q (z : Z) := B.P (c z) ⧸ radImage L z
  let b (z : Z) : Basis (Fin (finrank (B.K (c z)) (Q z))) (B.K (c z)) (Q z) :=
    Module.finBasis (B.K (c z)) (Q z)
  have hqpos : ∀ z : Z, 0 < finrank (B.K (c z)) (Q z) := fun z => by
    have hne : radImage L z ≠ ⊤ := radImage_ne_top L z
    have hnt : Nontrivial (Q z) := Submodule.Quotient.nontrivial_iff.mpr hne
    exact Module.finrank_pos
  have hqeq : ∀ {z w g}, σ.act z g = w →
      finrank (B.K (c z)) (Q z) = finrank (B.K (c w)) (Q w) := by
    intro z w g _
    exact radQuot_finrank_eq L z w
  let pres : Central.Prescription F G Z := {
    ρ := σ
    K := fun z => B.K (c z)
    p := fun z => finrank (B.K (c z)) (Q z)
    d := fun _ => 1
    hp := hqpos
    hd := fun _ => Nat.zero_lt_one
    p_eq := hqeq
    d_eq := fun _ => rfl
    σ := fun {z w g} e => B.γ (show B.ρ.act (c z) g = c w by rw [← e, L.leaves.equivariance])
    δ := fun _ => 1
    σ_one := fun z x => B.γ_one (c z) x
    σ_mul := fun a b x => B.γ_mul _ _ x
    δ_one := fun _ => rfl
    δ_mul := fun _ _ => ⟨1, by ext x y; simp [Matrix.one_apply]⟩ }
  let coord (z : Z) : Q z ≃ₗ[B.K (c z)] pres.Block z :=
    (b z).repr.trans
      ((Finsupp.linearEquivFunOnFinite (B.K (c z)) (B.K (c z)) _).trans
        (LinearEquiv.funCongrLeft (B.K (c z)) (B.K (c z)) (Equiv.prodUnique _ (Fin 1))))
  let arr (z : Z) : B.P (c z) →ₗ[B.K (c z)] pres.Block z :=
    (coord z).toLinearMap.comp (radImage L z).mkQ
  refine {
    O := Z
    pres := pres
    trans := L.trans
    child := id
    child_equiv := fun _ _ => rfl
    child_surj := Function.surjective_id
    extAlg := fun z => Algebra.id (B.K (c z))
    extTower := fun _ => IsScalarTower.right
    ext_σ := fun _ _ => rfl
    arrow := arr
    source_nec := ?_
    projAlg_proper := ?_
    dim_bound := ?_ }
  · intro z g u hu
    let eQ := radQuotEquiv L z g u hu
    let eBlk : SemilinearEquiv (B.γ (L.leaves.step z g)).toRingEquiv
        (pres.Block z) (pres.Block (σ.act z g)) :=
      (eQ.compLinearRight (coord z).symm).compLinearLeft (coord (σ.act z g))
    let A : pres.Free z (σ.act z g) :=
      Matrix.of fun r s => eBlk (Pi.single (r, (0 : Fin 1)) 1) (s, (0 : Fin 1))
    have htensor : ∀ w : pres.Block z,
        pres.tensor (rfl : σ.act z g = σ.act z g) A w = eBlk w := by
      intro w
      have hw : w = ∑ r : Fin (pres.p z), w (r, (0 : Fin 1)) • Pi.single (r, (0 : Fin 1)) 1 := by
        ext ⟨r, j⟩
        fin_cases j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hw, map_sum]
      ext ⟨s, j⟩
      fin_cases j
      simp only [Central.Prescription.tensor, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
        Function.comp_apply, Matrix.kroneckerMap_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fin.sum_univ_one, eBlk.map_smul]
      simp [pres, A, Matrix.one_apply]
    refine ⟨A, ?_, fun v => ?_⟩
    · have hfn : (pres.tensor (rfl : σ.act z g = σ.act z g) A : pres.Block z → pres.Block (σ.act z g)) =
          eBlk := funext htensor
      rw [hfn]
      exact eBlk.bijective
    · rw [htensor]
      change coord (σ.act z g) (eQ ((coord z).symm (coord z ((radImage L z).mkQ v)))) =
        coord (σ.act z g) ((radImage L (σ.act z g)).mkQ (B.eval (L.leaves.step z g) u v))
      rw [(coord z).symm_apply_apply]
      rfl
  · intro z
    have hbot : radImage L z ≠ ⊥ := idealImage_ne_bot L (radical_ne_bot_all L h₀ z)
    have htop : radImage L z ≠ ⊤ := radImage_ne_top L z
    obtain ⟨S, hS⟩ := B.exists_not_preserving hbot htop
    refine ⟨S, fun ⟨A, hA⟩ => hS fun v hv => ?_⟩
    have hv0 : arr z v = 0 := by
      change coord z ((radImage L z).mkQ v) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (radImage L z)).mpr hv, map_zero]
    have h1 := hA v
    rw [hv0, map_zero] at h1
    have h2 : (radImage L z).mkQ (S.unop v) = 0 := (coord z).injective (h1.symm.trans (map_zero _).symm)
    rw [Submodule.mkQ_apply] at h2
    exact (Submodule.Quotient.mk_eq_zero (radImage L z)).mp h2
  · intro z
    have hfilt : Finset.univ.filter (fun o : Z => id o = z) = {z} := by
      ext o
      simp
    rw [hfilt, Finset.sum_singleton]
    dsimp only [id]
    have hdim : finrank (B.K (c z)) (pres.Block z) = finrank (B.K (c z)) (Q z) :=
      (coord z).symm.finrank_eq
    rw [hdim]
    exact Submodule.finrank_quotient_le (radImage L z)

end RadicalCase

end GI.Auxiliary.SingleExponential.Components.Synchronization
