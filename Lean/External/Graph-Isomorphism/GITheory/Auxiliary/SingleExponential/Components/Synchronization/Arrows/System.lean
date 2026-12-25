module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Orbit

@[expose] public section

/-!
# Arrow conversion, semisimple case: the prescription and arrows of one orbit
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

local instance instSubFinite''' (z : Z) : Finite (L.sub z) :=
  Finite.of_injective Subtype.val Subtype.val_injective

local instance (p : PairIdx L) : Ring (CornerAlg L p) := cornerAlgRing L p
local instance (p : PairIdx L) : Finite (CornerAlg L p) := cornerAlgFinite L p
local instance (p : PairIdx L) : Finite (CenterField L p) := centerFieldFinite L p
local instance (p : PairIdx L) : AddCommGroup (SummandSub L p) := summandAddCommGroup L p
local instance (p : PairIdx L) : Module (B.K (c p.1)) (SummandSub L p) := summandModuleK L p
local instance (p : PairIdx L) : Finite (SummandSub L p) := summandFinite L p


local instance instOrbitFintype' [Fintype Z] (z₀ : Z) : Fintype (OrbitType L z₀) := by
  have _ : Finite (PairIdx L) := Finite.instSigma
  have _ : Finite (OrbitType L z₀) := Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite (OrbitType L z₀)

section SemisimpleOrbit

variable [∀ z, IsSemisimpleRing (L.sub z)]

local instance (p : PairIdx L) : Field (CenterField L p) := centerFieldInst L p
local instance (p : PairIdx L) : Algebra (B.K (c p.1)) (CenterField L p) := centerFieldAlgK L p
local instance (p : PairIdx L) : Algebra F (CenterField L p) := centerFieldAlgF L p
local instance (p : PairIdx L) : Algebra (CenterField L p) (CornerAlg L p) := cornerAlgAlgebraE L p
local instance (p : PairIdx L) : Module (CenterField L p) (SummandSub L p) := summandModuleE L p

def orbitPres (z₀ : Z) : Central.Prescription F G (OrbitType L z₀) where
  ρ := orbitAct L z₀
  K o := CenterField L o.val
  p _ := orbitQ L z₀
  d _ := orbitD L z₀
  hp _ := orbitQ_pos L z₀
  hd _ := orbitD_pos L z₀
  p_eq _ := rfl
  d_eq _ := rfl
  σ e := orbitSigma L e
  δ e := (orbitDelta L e).val
  σ_one := orbitSigma_one L
  σ_mul := orbitSigma_mul L
  δ_one o := orbitDelta_one L o ((orbitAct L z₀).act_one o)
  δ_mul := orbit_delta_mul L

def orbitProj (z₀ : Z) (o : OrbitType L z₀) :
    B.P (c o.val.1) →ₗ[B.K (c o.val.1)] SummandSub L o.val where
  toFun v := ⟨o.val.2.val.val.unop v, ⟨v, rfl⟩⟩
  map_add' v w := Subtype.ext (map_add _ v w)
  map_smul' r v := Subtype.ext (map_smul _ r v)

def orbitArrow (z₀ : Z) (o : OrbitType L z₀) :
    B.P (c o.val.1) →ₗ[B.K (c o.val.1)]
      (Fin (orbitQ L z₀) × Fin (orbitD L z₀) → CenterField L o.val) where
  toFun v := orbitCoord L z₀ o (orbitProj L z₀ o v)
  map_add' v w := by rw [map_add, map_add]
  map_smul' r v := by
    rw [map_smul (orbitProj L z₀ o) r v, ← summand_smul_K L o.val r (orbitProj L z₀ o v),
      (orbitCoord L z₀ o).map_smul]
    rfl

theorem orbit_proj_step {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g) (v : B.P (c o₁.val.1)) :
    orbitProj L z₀ o₂
        (B.eval (stepOf L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl)) u v) =
      orbitSummandStep L e u hu (orbitProj L z₀ o₁ v) :=
  Subtype.ext ((eval_central L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl) u hu
      o₁.val.2.property.2.1 v).trans
    (congrArg (fun y : L.sub o₂.val.1 => y.val.unop
        (B.eval (stepOf L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl)) u v))
      (orbit_step_label L e))).symm

/-- The correction of a source witness relative to the chosen leaf map. -/
def witnessUnit (z : Z) (g : G) (u : (B.CornerRing (c z))ˣ) : (B.CornerRing (c z))ˣ :=
  u * (L.leaves.U z g)⁻¹

omit [∀ z, IsSemisimpleRing (L.sub z)] in
theorem witnessUnit_mem (z : Z) (g : G) (u : (B.CornerRing (c z))ˣ) (hu : u ∈ L.leaves.S z g) :
    (witnessUnit L z g u).val ∈ L.sub z := (L.mem_sub_iff _ _).mpr hu

omit [∀ z, IsSemisimpleRing (L.sub z)] in
theorem witnessUnit_inv_mem (z : Z) (g : G) (u : (B.CornerRing (c z))ˣ)
    (hu : u ∈ L.leaves.S z g) : ((witnessUnit L z g u)⁻¹).val ∈ L.sub z :=
  (L.mem_sub_iff _ _).mpr (Projection.inverse_mem _ hu)

theorem orbit_step_unit {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g)
    (w : SummandSub L o₁.val) :
    orbitSummandStep L e u hu w =
      orbitSummandStep L e (L.leaves.U o₁.val.1 g) (L.leaves.base o₁.val.1 g)
        (cornerAct L o₁.val (cornerProjection o₁.val.2
          ⟨(witnessUnit L o₁.val.1 g u).val, witnessUnit_mem L o₁.val.1 g u hu⟩) w) := by
  have hu_eq : u = witnessUnit L o₁.val.1 g u * L.leaves.U o₁.val.1 g := by
    simp [witnessUnit, mul_assoc]
  exact Subtype.ext ((congrArg (fun x => B.eval (stepOf L
        (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl)) x w.val) hu_eq).trans
    ((B.eval_mul_left _ (witnessUnit L o₁.val.1 g u) (L.leaves.U o₁.val.1 g) w.val).trans
      (congrArg (B.eval _ (L.leaves.U o₁.val.1 g))
        (cornerAct_projection L o₁.val
          ⟨(witnessUnit L o₁.val.1 g u).val, witnessUnit_mem L o₁.val.1 g u hu⟩ w).symm)))

theorem orbit_general_factor {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g) :
    ∃ T : (Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o₂.val))ˣ,
      ∀ w : SummandSub L o₁.val,
        orbitCoord L z₀ o₂ (orbitSummandStep L e u hu w) =
          (orbitSigma L e ∘ orbitCoord L z₀ o₁ w) ᵥ* (T.val ⊗ₖ (orbitDelta L e).val) := by
  obtain ⟨T₀, hT₀⟩ := orbit_base_factor L e
  let Kmat := orbitUnitMatrix L z₀ o₁ (witnessUnit L o₁.val.1 g u)
    (witnessUnit_mem L o₁.val.1 g u hu) (witnessUnit_inv_mem L o₁.val.1 g u hu)
  refine ⟨Units.map (orbitSigma L e).toRingEquiv.mapMatrix.toMonoidHom Kmat * T₀, fun w => ?_⟩
  refine (congrArg (orbitCoord L z₀ o₂) (orbit_step_unit L e u hu w)).trans ?_
  refine (hT₀ _).trans ?_
  refine (congrArg (fun x => (orbitSigma L e ∘ x) ᵥ* (T₀.val ⊗ₖ (orbitDelta L e).val))
    (orbitCoord_act L z₀ o₁ _ w)).trans ?_
  exact vecMul_map_kron_one (orbitSigma L e).toRingEquiv (orbitCoord L z₀ o₁ w) Kmat.val T₀.val
    (orbitDelta L e).val

theorem orbit_source_nec (z₀ : Z) (o : OrbitType L z₀) (g : G)
    (u : (B.CornerRing (c o.val.1))ˣ) (hu : u ∈ L.leaves.S o.val.1 g) :
    ∃ A : (orbitPres L z₀).Free o ((orbitPres L z₀).ρ.act o g),
      Function.Bijective
        ((orbitPres L z₀).tensor
          (rfl : (orbitPres L z₀).ρ.act o g = (orbitPres L z₀).ρ.act o g) A) ∧
      ∀ v : B.P (c o.val.1),
        (orbitPres L z₀).tensor
          (rfl : (orbitPres L z₀).ρ.act o g = (orbitPres L z₀).ρ.act o g) A
          (orbitArrow L z₀ o v) =
        orbitArrow L z₀ ((orbitPres L z₀).ρ.act o g)
          (B.eval (stepOf L (show σ.act o.val.1 g = ((orbitAct L z₀).act o g).val.1 from rfl))
            u v) := by
  obtain ⟨T, hT⟩ := orbit_general_factor L
    (rfl : (orbitAct L z₀).act o g = (orbitAct L z₀).act o g) u hu
  refine ⟨T.val, semilinear_kron_bijective (orbitSigma L
    (rfl : (orbitAct L z₀).act o g = (orbitAct L z₀).act o g)).toRingEquiv T
      (orbitDelta L (rfl : (orbitAct L z₀).act o g = (orbitAct L z₀).act o g)), fun v => ?_⟩
  exact (hT (orbitProj L z₀ o v)).symm.trans
    (congrArg (orbitCoord L z₀ ((orbitAct L z₀).act o g)) (orbit_proj_step L rfl u hu v).symm)

theorem orbit_tensor_one (z₀ : Z) (o : OrbitType L z₀)
    (A : Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o.val))
    (w : Fin (orbitQ L z₀) × Fin (orbitD L z₀) → CenterField L o.val) :
    (orbitPres L z₀).tensor ((orbitPres L z₀).ρ.act_one o) A w = kronMap A 1 w := by
  have hσ : orbitSigma L ((orbitAct L z₀).act_one o) ∘ w = w :=
    funext fun i => orbitSigma_one L o _
  have hδ : (orbitDelta L ((orbitAct L z₀).act_one o)).val = 1 :=
    orbitDelta_one L o ((orbitAct L z₀).act_one o)
  exact congrArg₂ (fun (x : Fin (orbitQ L z₀) × Fin (orbitD L z₀) → CenterField L o.val)
    (D : Matrix (Fin (orbitD L z₀)) (Fin (orbitD L z₀)) (CenterField L o.val)) =>
      x ᵥ* (A ⊗ₖ D)) hσ hδ

theorem orbit_projAlg_mem (z₀ : Z) (o : OrbitType L z₀) (ha1 : o.val.2.val = 1)
    (S : B.CornerRing (c o.val.1))
    (A : Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o.val))
    (hA : ∀ v : B.P (c o.val.1),
      (orbitPres L z₀).tensor ((orbitPres L z₀).ρ.act_one o) A (orbitArrow L z₀ o v) =
        orbitArrow L z₀ o (S.unop v)) :
    S ∈ L.sub o.val.1 := by
  let b : CornerAlg L o.val := (orbitPhi L z₀ o).symm A
  have hstep : ∀ v, cornerAct L o.val b (orbitProj L z₀ o v) = orbitProj L z₀ o (S.unop v) :=
    fun v => (orbitCoord L z₀ o).injective ((orbitCoord_act L z₀ o b _).trans
      ((congrArg (fun M => kronMap M 1 (orbitCoord L z₀ o (orbitProj L z₀ o v)))
        ((orbitPhi L z₀ o).apply_symm_apply A)).trans
        ((orbit_tensor_one L z₀ o A _).symm.trans (hA v))))
  have ha_id : ∀ x : B.P (c o.val.1), o.val.2.val.val.unop x = x := fun x =>
    LinearMap.congr_fun (congrArg unop (congrArg Subtype.val ha1)) x
  have hEq : S = b.val.val := by
    apply unop_injective
    apply LinearMap.ext
    intro v
    have h : b.val.val.unop (o.val.2.val.val.unop v) = o.val.2.val.val.unop (S.unop v) :=
      congrArg Subtype.val (hstep v)
    exact (ha_id (S.unop v)).symm.trans (h.symm.trans (congrArg b.val.val.unop (ha_id v)))
  rw [hEq]
  exact b.val.property

theorem orbit_projAlg_proper (z₀ : Z) (o : OrbitType L z₀) :
    ∃ S : B.CornerRing (c o.val.1),
      ¬ ∃ A : (orbitPres L z₀).Free o o,
        ∀ v : B.P (c o.val.1),
          (orbitPres L z₀).tensor ((orbitPres L z₀).ρ.act_one o) A (orbitArrow L z₀ o v) =
            orbitArrow L z₀ o (S.unop v) := by
  by_cases ha1 : o.val.2.val = 1
  · have hSub : ∃ S : B.CornerRing (c o.val.1), S ∉ L.sub o.val.1 := by
      by_contra hall; push Not at hall
      exact L.sub_proper o.val.1 (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨S, hS⟩ := hSub
    exact ⟨S, fun ⟨A, hA⟩ => hS (orbit_projAlg_mem L z₀ o ha1 S A hA)⟩
  · let kerA : Submodule (B.K (c o.val.1)) (B.P (c o.val.1)) := LinearMap.ker o.val.2.val.val.unop
    have hbot : kerA ≠ ⊥ := by
      intro h; apply ha1
      apply Subtype.ext; apply unop_injective; apply LinearMap.ext; intro v
      have hv : v - o.val.2.val.val.unop v ∈ kerA := by
        change o.val.2.val.val.unop (v - o.val.2.val.val.unop v) = 0
        rw [map_sub, (mem_summandSub_iff L o.val _).mp ⟨v, rfl⟩, sub_self]
      rw [h] at hv
      exact (sub_eq_zero.mp hv).symm
    have htop : kerA ≠ ⊤ := by
      intro h; apply o.val.2.property.2.2.1
      apply Subtype.ext; apply unop_injective; apply LinearMap.ext; intro v
      exact (h.symm ▸ trivial : v ∈ kerA)
    obtain ⟨S, hS⟩ := B.exists_not_preserving hbot htop
    refine ⟨S, fun ⟨A, hA⟩ => hS fun v hv => ?_⟩
    have hsub : orbitProj L z₀ o v = 0 := Subtype.ext hv
    have hz : orbitArrow L z₀ o v = 0 := (congrArg (orbitCoord L z₀ o) hsub).trans (map_zero _)
    have h0 : orbitCoord L z₀ o (orbitProj L z₀ o (S.unop v)) = 0 :=
      (hA v).symm.trans ((congrArg (fun x => (orbitPres L z₀).tensor
        ((orbitPres L z₀).ρ.act_one o) A x) hz).trans (map_zero _))
    exact congrArg Subtype.val ((orbitCoord L z₀ o).injective (h0.trans (map_zero _).symm))

/-- The center field of the base corner acts on the extension field of each orbit index. -/
@[instance_reducible]
def orbitPresAlgK (z₀ : Z) (o : OrbitType L z₀) :
    Algebra (B.K (c o.val.1)) ((orbitPres L z₀).K o) := centerFieldAlgK L o.val

local instance (z₀ : Z) (o : OrbitType L z₀) :
    Algebra (B.K (c o.val.1)) ((orbitPres L z₀).K o) := orbitPresAlgK L z₀ o

theorem orbit_dim_bound [Fintype Z] [DecidableEq Z] (z₀ z : Z) :
    (∑ o ∈ Finset.univ.filter (fun o : OrbitType L z₀ => o.val.1 = z),
      finrank (B.K (c o.val.1)) ((orbitPres L z₀).Block o)) ≤
      finrank (B.K (c z)) (B.P (c z)) := by
  classical
  have hdim_o : ∀ o : OrbitType L z₀,
      finrank (B.K (c o.val.1)) ((orbitPres L z₀).Block o) =
        finrank (B.K (c o.val.1)) (LinearMap.range o.val.2.val.val.unop) := by
    intro o
    let eK : SummandSub L o.val ≃ₗ[B.K (c o.val.1)] (orbitPres L z₀).Block o := {
      toEquiv := (orbitCoord L z₀ o).toEquiv
      map_add' := (orbitCoord L z₀ o).map_add
      map_smul' := fun r v =>
        (congrArg (orbitCoord L z₀ o) (summand_smul_K L o.val r v).symm).trans
          (((orbitCoord L z₀ o).map_smul _ _).trans
            (funext fun i => (Algebra.smul_def r (orbitCoord L z₀ o v i)).symm)) }
    exact eK.symm.finrank_eq
  have hsum_le : ∀ (s : Finset (Label (L.sub z))),
      ∑ a ∈ s, finrank (B.K (c z)) (LinearMap.range a.val.val.unop) =
        finrank (B.K (c z))
          (⨆ a ∈ s, LinearMap.range a.val.val.unop : Submodule (B.K (c z)) (B.P (c z))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hbot : (⨆ a ∈ (∅ : Finset (Label (L.sub z))),
          LinearMap.range a.val.val.unop : Submodule (B.K (c z)) (B.P (c z))) = ⊥ := by
        simp [Finset.notMem_empty]
      rw [Finset.sum_empty, hbot, finrank_bot]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, Finset.iSup_insert]
      have hdisj : LinearMap.range a.val.val.unop ⊓
          (⨆ b ∈ s, LinearMap.range b.val.val.unop) = ⊥ := by
        rw [eq_bot_iff]
        intro v ⟨hva, hvs⟩
        have hkill : (⨆ b ∈ s, LinearMap.range b.val.val.unop) ≤
            LinearMap.ker a.val.val.unop := by
          apply iSup₂_le; intro b hb; rintro _ ⟨w, rfl⟩
          change a.val.val.unop (b.val.val.unop w) = 0
          have hne : b ≠ a := fun h => ha (h ▸ hb)
          have h0 : (b.val * a.val).val = 0 := congrArg Subtype.val (label_mul_eq_zero hne)
          simpa [row_mul] using LinearMap.congr_fun (congrArg unop h0) w
        exact ((mem_summandSub_iff L ⟨z, a⟩ v).mp hva).symm.trans (hkill hvs)
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range a.val.val.unop) (⨆ b ∈ s, LinearMap.range b.val.val.unop)
      rw [hdisj, finrank_bot, add_zero] at hadd
      exact hadd.symm
  let filt := Finset.univ.filter (fun o : OrbitType L z₀ => o.val.1 = z)
  let toLbl : (o : OrbitType L z₀) → o ∈ filt → Label (L.sub z) := fun o ho =>
    (Finset.mem_filter.mp ho).2 ▸ o.val.2
  have htoLbl_inj : ∀ (o₁ : OrbitType L z₀) (h₁ : o₁ ∈ filt)
      (o₂ : OrbitType L z₀) (h₂ : o₂ ∈ filt), toLbl o₁ h₁ = toLbl o₂ h₂ → o₁ = o₂ := by
    intro o₁ h₁ o₂ h₂ heq
    have hz₁ : o₁.val.1 = z := (Finset.mem_filter.mp h₁).2
    have hz₂ : o₂.val.1 = z := (Finset.mem_filter.mp h₂).2
    apply Subtype.ext
    rcases o₁ with ⟨⟨z₁, a₁⟩, _⟩; rcases o₂ with ⟨⟨z₂, a₂⟩, _⟩
    dsimp only at hz₁ hz₂; subst hz₁; subst hz₂
    exact congrArg (Sigma.mk _) heq
  let s : Finset (Label (L.sub z)) := filt.attach.image fun o => toLbl o.val o.property
  have hsum_eq : ∑ o ∈ filt, finrank (B.K (c o.val.1)) ((orbitPres L z₀).Block o) =
      ∑ a ∈ s, finrank (B.K (c z)) (LinearMap.range a.val.val.unop) := by
    rw [Finset.sum_image (by
      rintro ⟨o₁, h₁⟩ _ ⟨o₂, h₂⟩ _ heq
      exact Subtype.ext (htoLbl_inj o₁ h₁ o₂ h₂ heq))]
    rw [← Finset.sum_attach filt
      (fun o => finrank (B.K (c o.val.1)) ((orbitPres L z₀).Block o))]
    refine Finset.sum_congr rfl fun ⟨o, ho⟩ _ => ?_
    have hz : o.val.1 = z := (Finset.mem_filter.mp ho).2
    rw [hdim_o o]
    rcases o with ⟨⟨z', a⟩, _⟩
    dsimp only [toLbl] at hz ⊢
    subst hz; rfl
  rw [hsum_eq, hsum_le s]
  exact Submodule.finrank_le _

def convertSemisimpleAux [Fintype Z] [DecidableEq Z] (z₀ : Z) : ArrowSystem B L where
  O := OrbitType L z₀
  finO := instOrbitFintype' L z₀
  pres := orbitPres L z₀
  trans := orbitTrans L z₀
  child := fun o => o.val.1
  child_equiv _ _ := rfl
  child_surj := orbitChild_surj L z₀
  extAlg o := orbitPresAlgK L z₀ o
  extTower _ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  ext_σ e r := orbitSigma_K L e r
  arrow := orbitArrow L z₀
  source_nec := orbit_source_nec L z₀
  projAlg_proper := orbit_projAlg_proper L z₀
  dim_bound := orbit_dim_bound L z₀

end SemisimpleOrbit

end SummandCoord

end SemisimpleCase

end GI.Auxiliary.SingleExponential.Components.Synchronization
