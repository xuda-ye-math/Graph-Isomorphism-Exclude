module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Coord
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Twist

@[expose] public section

/-!
# Arrow conversion, semisimple case: one transitive orbit of summands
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

local instance instSubFinite'' (z : Z) : Finite (L.sub z) :=
  Finite.of_injective Subtype.val Subtype.val_injective

local instance (p : PairIdx L) : Ring (CornerAlg L p) := cornerAlgRing L p
local instance (p : PairIdx L) : Finite (CornerAlg L p) := cornerAlgFinite L p
local instance (p : PairIdx L) : Finite (CenterField L p) := centerFieldFinite L p
local instance (p : PairIdx L) : AddCommGroup (SummandSub L p) := summandAddCommGroup L p
local instance (p : PairIdx L) : Module (B.K (c p.1)) (SummandSub L p) := summandModuleK L p
local instance (p : PairIdx L) : Finite (SummandSub L p) := summandFinite L p


/-- Single transitive orbit of primitive central idempotents `(z, a)` over `Z`. -/
abbrev OrbitType (z₀ : Z) : Type :=
  { p : PairIdx L // ∃ g : G, (pairAct L).act ⟨z₀, baseLabel L z₀⟩ g = p }

local instance instOrbitFintype [Fintype Z] (z₀ : Z) : Fintype (OrbitType L z₀) := by
  have _ : Finite (PairIdx L) := Finite.instSigma
  have _ : Finite (OrbitType L z₀) := Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite (OrbitType L z₀)

def orbitAct (z₀ : Z) : RightAction G (OrbitType L z₀) where
  act o g := ⟨(pairAct L).act o.val g, by
    obtain ⟨h, hh⟩ := o.property
    exact ⟨h * g, by rw [← hh, (pairAct L).act_mul]⟩⟩
  act_one o := Subtype.ext ((pairAct L).act_one o.val)
  act_mul o g h := Subtype.ext ((pairAct L).act_mul o.val g h)

theorem orbitTrans (z₀ : Z) (o₁ o₂ : OrbitType L z₀) :
    ∃ g : G, (orbitAct L z₀).act o₁ g = o₂ := by
  obtain ⟨g₁, hg₁⟩ := o₁.property
  obtain ⟨g₂, hg₂⟩ := o₂.property
  refine ⟨g₁⁻¹ * g₂, Subtype.ext ?_⟩
  change (pairAct L).act o₁.val (g₁⁻¹ * g₂) = o₂.val
  rw [← hg₁, ← (pairAct L).act_mul, mul_inv_cancel_left, hg₂]

theorem orbitChild_surj (z₀ : Z) :
    Function.Surjective (fun o : OrbitType L z₀ => o.val.1) := fun z => by
  obtain ⟨g, rfl⟩ := L.trans z₀ z
  exact ⟨⟨(pairAct L).act ⟨z₀, baseLabel L z₀⟩ g, ⟨g, rfl⟩⟩, rfl⟩

theorem orbit_step_label {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂) :
    (subStep L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl)).symm o₁.val.2.val =
      o₂.val.2.val := by
  have hev : (pairAct L).act o₁.val g = o₂.val := congrArg Subtype.val e
  rcases o₁ with ⟨⟨z₁, a₁⟩, _⟩
  rcases o₂ with ⟨⟨z₂, a₂⟩, _⟩
  change (pairAct L).act ⟨z₁, a₁⟩ g = ⟨z₂, a₂⟩ at hev
  have hz : σ.act z₁ g = z₂ := congrArg Sigma.fst hev
  have ha : ∀ h : σ.act z₁ g = z₂,
      h ▸ labelTransport L (rfl : σ.act z₁ g = σ.act z₁ g) a₁ = a₂ := by
    intro h; subst h; exact eq_of_heq (Sigma.mk.inj hev).2
  have hEq := ha hz
  subst hz
  exact congrArg Subtype.val hEq

def orbitCornerStep {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂) : CornerAlg L o₁.val ≃+* CornerAlg L o₂.val :=
  cornerEquivOfRingEquiv (subStep L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl)).symm
    o₁.val.2 o₂.val.2 (orbit_step_label L e)

theorem eval_central {z w : Z} {g : G} (e : σ.act z g = w)
    (u : (B.CornerRing (c z))ˣ) (hu : u ∈ L.leaves.S z g)
    {x : L.sub z} (hx : ∀ y : L.sub z, x * y = y * x) (v : B.P (c z)) :
    B.eval (stepOf L e) u (x.val.unop v) =
      ((subStep L e).symm x).val.unop (B.eval (stepOf L e) u v) := by
  have h := eval_subWitness_symm L e u hu x v
  rwa [subWitness_symm_central L e u hu hx] at h

theorem cornerAct_projection (p : PairIdx L) (k : L.sub p.1) (v : SummandSub L p) :
    (cornerAct L p (cornerProjection p.2 k) v).val = k.val.unop v.val := by
  have hv' : p.2.val.val.unop (k.val.unop v.val) = k.val.unop (p.2.val.val.unop v.val) :=
    LinearMap.congr_fun (congrArg unop (congrArg Subtype.val (p.2.property.2.1 k).symm)) v.val
  exact hv'.trans (congrArg k.val.unop ((mem_summandSub_iff L p v.val).mp v.property))

/-- The unit of a corner cut out by a unit of the leaf algebra. -/
def cornerUnit (p : PairIdx L) (ku : (B.CornerRing (c p.1))ˣ)
    (hk : ku.val ∈ L.sub p.1) (hk' : (ku⁻¹).val ∈ L.sub p.1) : (CornerAlg L p)ˣ where
  val := cornerProjection p.2 ⟨ku.val, hk⟩
  inv := cornerProjection p.2 ⟨(ku⁻¹).val, hk'⟩
  val_inv := by
    change cornerProjection p.2 ⟨ku.val, hk⟩ * cornerProjection p.2 ⟨(ku⁻¹).val, hk'⟩ = 1
    rw [← map_mul]
    exact (congrArg _ (Subtype.ext (Units.mul_inv ku))).trans (map_one _)
  inv_val := by
    change cornerProjection p.2 ⟨(ku⁻¹).val, hk'⟩ * cornerProjection p.2 ⟨ku.val, hk⟩ = 1
    rw [← map_mul]
    exact (congrArg _ (Subtype.ext (Units.inv_mul ku))).trans (map_one _)

theorem cornerUnit_val (p : PairIdx L) (ku : (B.CornerRing (c p.1))ˣ)
    (hk : ku.val ∈ L.sub p.1) (hk' : (ku⁻¹).val ∈ L.sub p.1) :
    (cornerUnit L p ku hk hk').val = cornerProjection p.2 ⟨ku.val, hk⟩ := rfl

/-- The identity correction of a leaf, relative to the unit of the motion. -/
def identityUnit (z : Z) : (B.CornerRing (c z))ˣ :=
  L.leaves.U z 1 * (B.motion.unit (c z))⁻¹

theorem eval_identity (z : Z) (v : B.P (c z)) :
    B.eval (stepOf L (σ.act_one z)) (L.leaves.U z 1) v = (identityUnit L z).val.unop v := by
  have hu_eq : L.leaves.U z 1 = identityUnit L z * B.motion.unit (c z) := by
    simp [identityUnit, mul_assoc]
  have h1 : B.eval (stepOf L (σ.act_one z)) (L.leaves.U z 1) v =
      B.eval (B.ρ.act_one (c z)) (identityUnit L z * B.motion.unit (c z)) v :=
    congrArg (fun u => B.eval (B.ρ.act_one (c z)) u v) hu_eq
  rw [h1, B.eval_mul_left, B.eval_unit]

/-- The correction comparing the product of two chosen leaf maps with the chosen map of the
product. -/
def productUnit (z : Z) (g h : G) : (B.CornerRing (c z))ˣ :=
  B.motion.mul (L.leaves.step z g) (L.leaves.step (σ.act z g) h)
    (L.leaves.U z g) (L.leaves.U (σ.act z g) h) * (L.leaves.U z (g * h))⁻¹

theorem productUnit_mem (z : Z) (g h : G) : (productUnit L z g h).val ∈ L.sub z :=
  (L.mem_sub_iff _ _).mpr (L.leaves.product z g h)

theorem productUnit_inv_mem (z : Z) (g h : G) : ((productUnit L z g h)⁻¹).val ∈ L.sub z :=
  (L.mem_sub_iff _ _).mpr (Projection.inverse_mem _ (L.leaves.product z g h))

theorem eval_product {z₁ z₂ z₃ : Z} {g h : G}
    (ea : σ.act z₁ g = z₂) (eb : σ.act z₂ h = z₃) (v : B.P (c z₁)) :
    B.eval (stepOf L eb) (L.leaves.U z₂ h) (B.eval (stepOf L ea) (L.leaves.U z₁ g) v) =
      B.eval (stepOf L (chain ea eb)) (L.leaves.U z₁ (g * h))
        ((productUnit L z₁ g h).val.unop v) := by
  subst ea; subst eb
  have hmul_eq : B.motion.mul (L.leaves.step z₁ g) (L.leaves.step (σ.act z₁ g) h)
      (L.leaves.U z₁ g) (L.leaves.U (σ.act z₁ g) h) =
      productUnit L z₁ g h * L.leaves.U z₁ (g * h) := by simp [productUnit, mul_assoc]
  refine (B.eval_mul (L.leaves.step z₁ g) (L.leaves.step (σ.act z₁ g) h)
    (L.leaves.U z₁ g) (L.leaves.U (σ.act z₁ g) h) v).symm.trans ?_
  rw [hmul_eq]
  exact B.eval_mul_left _ _ _ v

theorem centerField_ext {p : PairIdx L} {x y : CenterField L p}
    (h : (x.val.val : L.sub p.1) = y.val.val) : x = y := Subtype.ext (Subtype.ext h)

section SemisimpleOrbit

variable [∀ z, IsSemisimpleRing (L.sub z)]

local instance (p : PairIdx L) : Field (CenterField L p) := centerFieldInst L p
local instance (p : PairIdx L) : Algebra (B.K (c p.1)) (CenterField L p) := centerFieldAlgK L p
local instance (p : PairIdx L) : Algebra F (CenterField L p) := centerFieldAlgF L p
local instance (p : PairIdx L) : Algebra (CenterField L p) (CornerAlg L p) := cornerAlgAlgebraE L p
local instance (p : PairIdx L) : Module (CenterField L p) (SummandSub L p) := summandModuleE L p

theorem centerField_algebraMap_K (p : PairIdx L) (r : B.K (c p.1)) :
    ((algebraMap (B.K (c p.1)) (CenterField L p) r).val.val : L.sub p.1) =
      algebraMap (B.K (c p.1)) (L.sub p.1) r * p.2.val := rfl

theorem centerField_algebraMap_F (p : PairIdx L) (r : F) :
    algebraMap F (CenterField L p) r =
      algebraMap (B.K (c p.1)) (CenterField L p) (algebraMap F (B.K (c p.1)) r) := rfl

/-- The field motion of the center fields along one orbit step, as a ring isomorphism. -/
def orbitSigmaRing {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂) :
    CenterField L o₁.val ≃+* CenterField L o₂.val :=
  centerEquivOfCornerEquiv o₁.val.2 o₂.val.2 (orbitCornerStep L e)

theorem orbitSigmaRing_val {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂) (x : CenterField L o₁.val) :
    ((orbitSigmaRing L e x).val.val : L.sub o₂.val.1) =
      (subStep L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl)).symm x.val.val := rfl

theorem orbitSigmaRing_K {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂) (r : B.K (c o₁.val.1)) :
    orbitSigmaRing L e (algebraMap (B.K (c o₁.val.1)) (CenterField L o₁.val) r) =
      algebraMap (B.K (c o₂.val.1)) (CenterField L o₂.val)
        (B.γ (stepOf L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl)) r) := by
  apply centerField_ext
  refine (orbitSigmaRing_val L e _).trans ?_
  refine (congrArg (subStep L _).symm (centerField_algebraMap_K L o₁.val r)).trans ?_
  refine (map_mul _ _ _).trans ?_
  refine Eq.trans ?_ (centerField_algebraMap_K L o₂.val _).symm
  exact congrArg₂ (· * ·) (subStep_symm_algebraMap L _ r) (orbit_step_label L e)

def orbitSigma {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂) :
    CenterField L o₁.val ≃ₐ[F] CenterField L o₂.val :=
  AlgEquiv.ofRingEquiv (f := orbitSigmaRing L e) fun r => by
    rw [centerField_algebraMap_F, centerField_algebraMap_F, orbitSigmaRing_K,
      (B.γ (stepOf L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl))).commutes r]

theorem orbitSigma_apply {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂) (x : CenterField L o₁.val) :
    orbitSigma L e x = orbitSigmaRing L e x := rfl

theorem orbitSigma_K {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂) (r : B.K (c o₁.val.1)) :
    orbitSigma L e (algebraMap (B.K (c o₁.val.1)) (CenterField L o₁.val) r) =
      algebraMap (B.K (c o₂.val.1)) (CenterField L o₂.val)
        (B.γ (stepOf L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl)) r) :=
  orbitSigmaRing_K L e r

theorem orbitSigma_one {z₀ : Z} (o : OrbitType L z₀) (x : CenterField L o.val) :
    orbitSigma L ((orbitAct L z₀).act_one o) x = x := by
  apply centerField_ext
  refine (orbitSigmaRing_val L _ x).trans ?_
  exact subStep_symm_one_central L o.val.1 (corner_center_central o.val.2 x)

theorem orbitSigma_mul {z₀ : Z} {o₁ o₂ o₃ : OrbitType L z₀} {g h : G}
    (a : (orbitAct L z₀).act o₁ g = o₂) (b : (orbitAct L z₀).act o₂ h = o₃)
    (x : CenterField L o₁.val) :
    orbitSigma L b (orbitSigma L a x) = orbitSigma L (chain a b) x := by
  apply centerField_ext
  refine (orbitSigmaRing_val L b _).trans ?_
  refine (congrArg (subStep L _).symm (orbitSigmaRing_val L a x)).trans ?_
  refine Eq.trans ?_ (orbitSigmaRing_val L (chain a b) x).symm
  exact subStep_symm_mul_central L _ _ (corner_center_central o₁.val.2 x)

def orbitSummandStep {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g) :
    SemilinearEquiv (orbitSigma L e).toRingEquiv (SummandSub L o₁.val) (SummandSub L o₂.val) :=
  let ez : σ.act o₁.val.1 g = o₂.val.1 := by rw [← e]; rfl
  have hmap_a : ∀ v : B.P (c o₁.val.1),
      B.eval (stepOf L ez) u (o₁.val.2.val.val.unop v) =
        o₂.val.2.val.val.unop (B.eval (stepOf L ez) u v) := fun v => by
    have h1 := eval_subWitness_symm L ez u hu o₁.val.2.val v
    rw [subWitness_symm_central L ez u hu o₁.val.2.property.2.1, orbit_step_label L e] at h1
    exact h1
  have hmem_fwd : ∀ v : SummandSub L o₁.val,
      B.eval (stepOf L ez) u v.val ∈ LinearMap.range o₂.val.2.val.val.unop := fun v => by
    rw [mem_summandSub_iff L o₂.val]
    have hv : o₁.val.2.val.val.unop v.val = v.val := (mem_summandSub_iff L o₁.val v.val).mp v.property
    exact (hmap_a v.val).symm.trans (congrArg (B.eval (stepOf L ez) u) hv)
  have hmem_bwd : ∀ w : SummandSub L o₂.val,
      (B.eval (stepOf L ez) u).symm w.val ∈ LinearMap.range o₁.val.2.val.val.unop := fun w => by
    rw [mem_summandSub_iff L o₁.val]
    apply (B.eval (stepOf L ez) u).injective
    have hw : o₂.val.2.val.val.unop w.val = w.val := (mem_summandSub_iff L o₂.val w.val).mp w.property
    exact (hmap_a _).trans (by rw [(B.eval (stepOf L ez) u).apply_symm_apply, hw])
  { toAddEquiv := {
      toFun := fun v => ⟨B.eval (stepOf L ez) u v.val, hmem_fwd v⟩
      invFun := fun w => ⟨(B.eval (stepOf L ez) u).symm w.val, hmem_bwd w⟩
      left_inv := fun v => Subtype.ext ((B.eval (stepOf L ez) u).symm_apply_apply v.val)
      right_inv := fun w => Subtype.ext ((B.eval (stepOf L ez) u).apply_symm_apply w.val)
      map_add' := fun v₁ v₂ => Subtype.ext ((B.eval (stepOf L ez) u).map_add v₁.val v₂.val) }
    map_smul' := fun x v => by
      apply Subtype.ext
      refine (eval_central L ez u hu (corner_center_central o₁.val.2 x) v.val).trans ?_
      exact congrArg (fun y : L.sub o₂.val.1 => y.val.unop (B.eval (stepOf L ez) u v.val))
        (orbitSigmaRing_val L e x).symm }

-- Uniform per-orbit matrix and multiplicity dimensions and coordinates.
theorem corner_matrix_exists (p : PairIdx L) :
    ∃ q : ℕ, 0 < q ∧
      Nonempty (CornerAlg L p ≃ₐ[CenterField L p] Matrix (Fin q) (Fin q) (CenterField L p)) :=
  simple_matrix_equiv (K := B.K (c p.1)) (B := Corner p.2)

def rawQ (p : PairIdx L) : ℕ :=
  Classical.choose (corner_matrix_exists L p)

theorem rawQ_pos (p : PairIdx L) : 0 < rawQ L p :=
  (Classical.choose_spec (corner_matrix_exists L p)).1

def rawPhi (p : PairIdx L) :
    CornerAlg L p ≃ₐ[CenterField L p] Matrix (Fin (rawQ L p)) (Fin (rawQ L p)) (CenterField L p) :=
  Classical.choice (Classical.choose_spec (corner_matrix_exists L p)).2

def rawBuilt (p : PairIdx L) :=
  buildCoord L p (rawQ L p) (rawQ_pos L p) (rawPhi L p)

def rawD (p : PairIdx L) : ℕ := (rawBuilt L p).1

theorem rawD_pos (p : PairIdx L) : 0 < rawD L p := (rawBuilt L p).2.1

def rawCoord (p : PairIdx L) :
    SummandSub L p ≃ₗ[CenterField L p] (Fin (rawQ L p) × Fin (rawD L p) → CenterField L p) :=
  (rawBuilt L p).2.2.1

theorem rawCoord_act (p : PairIdx L) (b : CornerAlg L p) (v : SummandSub L p) :
    rawCoord L p (cornerAct L p b v) = kronMap (rawPhi L p b) 1 (rawCoord L p v) :=
  (rawBuilt L p).2.2.2 b v

def baseOrbit (z₀ : Z) : OrbitType L z₀ :=
  ⟨⟨z₀, baseLabel L z₀⟩, ⟨1, (pairAct L).act_one _⟩⟩

def orbitQ (z₀ : Z) : ℕ := rawQ L (baseOrbit L z₀).val
def orbitD (z₀ : Z) : ℕ := rawD L (baseOrbit L z₀).val
theorem orbitQ_pos (z₀ : Z) : 0 < orbitQ L z₀ := rawQ_pos L _
theorem orbitD_pos (z₀ : Z) : 0 < orbitD L z₀ := rawD_pos L _

theorem natCard_matrix_fin {E : Type*} [Finite E] (n : ℕ) :
    Nat.card (Matrix (Fin n) (Fin n) E) = Nat.card E ^ (n * n) := by
  change Nat.card (Fin n → Fin n → E) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul]

theorem rawQ_eq (z₀ : Z) (o : OrbitType L z₀) : rawQ L o.val = orbitQ L z₀ := by
  obtain ⟨g, hg⟩ := orbitTrans L z₀ o (baseOrbit L z₀)
  have hE : Nat.card (CenterField L o.val) = Nat.card (CenterField L (baseOrbit L z₀).val) :=
    Nat.card_congr (orbitSigma L hg).toEquiv
  have hC : Nat.card (CornerAlg L o.val) = Nat.card (CornerAlg L (baseOrbit L z₀).val) :=
    Nat.card_congr (orbitCornerStep L hg).toEquiv
  have h1 : Nat.card (CornerAlg L o.val) =
      Nat.card (CenterField L o.val) ^ (rawQ L o.val * rawQ L o.val) :=
    (Nat.card_congr (rawPhi L o.val).toEquiv).trans (natCard_matrix_fin (rawQ L o.val))
  have h2 : Nat.card (CornerAlg L (baseOrbit L z₀).val) =
      Nat.card (CenterField L (baseOrbit L z₀).val) ^ (orbitQ L z₀ * orbitQ L z₀) :=
    (Nat.card_congr (rawPhi L (baseOrbit L z₀).val).toEquiv).trans (natCard_matrix_fin (orbitQ L z₀))
  rw [h1, h2, ← hE] at hC
  have hgt : 1 < Nat.card (CenterField L o.val) := Finite.one_lt_card
  have hsq : rawQ L o.val * rawQ L o.val = orbitQ L z₀ * orbitQ L z₀ :=
    Nat.pow_right_injective hgt hC
  nlinarith

theorem rawD_eq (z₀ : Z) (o : OrbitType L z₀) : rawD L o.val = orbitD L z₀ := by
  obtain ⟨g, hg⟩ := orbitTrans L z₀ o (baseOrbit L z₀)
  have hE : Nat.card (CenterField L o.val) = Nat.card (CenterField L (baseOrbit L z₀).val) :=
    Nat.card_congr (orbitSigma L hg).toEquiv
  have hP : Nat.card (SummandSub L o.val) = Nat.card (SummandSub L (baseOrbit L z₀).val) :=
    Nat.card_congr (orbitSummandStep L hg (L.leaves.U o.val.1 g) (L.leaves.base o.val.1 g)).toEquiv
  have h1 : Nat.card (SummandSub L o.val) =
      Nat.card (CenterField L o.val) ^ (rawQ L o.val * rawD L o.val) := by
    rw [Nat.card_congr (rawCoord L o.val).toEquiv]
    simp [Nat.card_pi, Fintype.card_fin]
  have h2 : Nat.card (SummandSub L (baseOrbit L z₀).val) =
      Nat.card (CenterField L (baseOrbit L z₀).val) ^ (orbitQ L z₀ * orbitD L z₀) := by
    rw [Nat.card_congr (rawCoord L (baseOrbit L z₀).val).toEquiv]
    simp [Nat.card_pi, Fintype.card_fin]
    rfl
  rw [h1, h2, ← hE, rawQ_eq L z₀ o] at hP
  have hgt : 1 < Nat.card (CenterField L o.val) := Finite.one_lt_card
  have hmul : orbitQ L z₀ * rawD L o.val = orbitQ L z₀ * orbitD L z₀ :=
    Nat.pow_right_injective hgt hP
  exact Nat.eq_of_mul_eq_mul_left (orbitQ_pos L z₀) hmul

def orbitPhi (z₀ : Z) (o : OrbitType L z₀) :
    CornerAlg L o.val ≃ₐ[CenterField L o.val]
      Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o.val) :=
  (rawPhi L o.val).trans (Matrix.reindexAlgEquiv (CenterField L o.val) (CenterField L o.val)
    (finCongr (rawQ_eq L z₀ o)))

def orbitCoord (z₀ : Z) (o : OrbitType L z₀) :
    SummandSub L o.val ≃ₗ[CenterField L o.val]
      (Fin (orbitQ L z₀) × Fin (orbitD L z₀) → CenterField L o.val) :=
  (rawCoord L o.val).trans (LinearEquiv.funCongrLeft (CenterField L o.val) (CenterField L o.val)
    (Equiv.prodCongr (finCongr (rawQ_eq L z₀ o)).symm (finCongr (rawD_eq L z₀ o)).symm))

theorem orbitCoord_act (z₀ : Z) (o : OrbitType L z₀)
    (b : CornerAlg L o.val) (v : SummandSub L o.val) :
    orbitCoord L z₀ o (cornerAct L o.val b v) =
      kronMap (orbitPhi L z₀ o b) 1 (orbitCoord L z₀ o v) := by
  funext ⟨r, x⟩
  have h1 := congrFun (rawCoord_act L o.val b v)
    ((finCongr (rawQ_eq L z₀ o)).symm r, (finCongr (rawD_eq L z₀ o)).symm x)
  change rawCoord L o.val (cornerAct L o.val b v)
      ((finCongr (rawQ_eq L z₀ o)).symm r, (finCongr (rawD_eq L z₀ o)).symm x) = _
  rw [h1]
  simp only [kronMap_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]
  refine (Equiv.sum_comp (finCongr (rawQ_eq L z₀ o)).symm _).symm.trans ?_
  refine Finset.sum_congr rfl fun r' _ => ?_
  refine (Equiv.sum_comp (finCongr (rawD_eq L z₀ o)).symm _).symm.trans ?_
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp [orbitCoord, orbitPhi, Matrix.reindexAlgEquiv, Matrix.reindex,
    Matrix.submatrix_apply, Matrix.one_apply]

/-- One orbit step in the uniform matrix coordinates of its two summands. -/
def orbitPhiStep {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g) :
    SemilinearEquiv (orbitSigma L e).toRingEquiv
      (Fin (orbitQ L z₀) × Fin (orbitD L z₀) → CenterField L o₁.val)
      (Fin (orbitQ L z₀) × Fin (orbitD L z₀) → CenterField L o₂.val) :=
  ((orbitSummandStep L e u hu).compLinearRight (orbitCoord L z₀ o₁).symm).compLinearLeft
    (orbitCoord L z₀ o₂)

theorem orbitPhiStep_coord {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g)
    (v : SummandSub L o₁.val) :
    orbitPhiStep L e u hu (orbitCoord L z₀ o₁ v) =
      orbitCoord L z₀ o₂ (orbitSummandStep L e u hu v) :=
  congrArg (fun x => orbitCoord L z₀ o₂ (orbitSummandStep L e u hu x))
    ((orbitCoord L z₀ o₁).symm_apply_apply v)

omit [∀ z, IsSemisimpleRing (L.sub z)] in
theorem orbit_witness_label {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g) :
    subWitness L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl) u hu o₂.val.2.val =
      o₁.val.2.val := by
  have h1 := (subWitness_symm_central L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl)
    u hu o₁.val.2.property.2.1).trans (orbit_step_label L e)
  exact (congrArg (subWitness L _ u hu) h1).symm.trans ((subWitness L _ u hu).apply_symm_apply _)

/-- The corner isomorphism induced by a witness of one orbit step. -/
def orbitWitCorner {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g) :
    CornerAlg L o₂.val ≃+* CornerAlg L o₁.val :=
  cornerEquivOfRingEquiv (subWitness L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl) u hu)
    o₂.val.2 o₁.val.2 (orbit_witness_label L e u hu)

theorem orbitSigma_symm_val {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂) (r : CenterField L o₂.val) :
    (((orbitSigma L e).symm r).val.val : L.sub o₁.val.1) =
      subStep L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl) r.val.val := rfl

theorem orbitWitCorner_center {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g)
    (r : CenterField L o₂.val) :
    orbitWitCorner L e u hu r.val = ((orbitSigma L e).symm r).val := by
  apply Subtype.ext
  refine Eq.trans ?_ (orbitSigma_symm_val L e r).symm
  have hc : ∀ y : L.sub o₁.val.1,
      subStep L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl) r.val.val * y =
        y * subStep L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl) r.val.val :=
    corner_center_central o₁.val.2 ((orbitSigma L e).symm r)
  have h1 := subWitness_symm_central L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl)
    u hu hc
  have h2 := (congrArg (subWitness L _ u hu) h1).symm.trans
    ((subWitness L _ u hu).apply_symm_apply _)
  exact (congrArg (subWitness L _ u hu) ((subStep L _).symm_apply_apply r.val.val)).symm.trans h2

theorem orbitSummandStep_act {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g)
    (b₂ : CornerAlg L o₂.val) (v : SummandSub L o₁.val) :
    orbitSummandStep L e u hu (cornerAct L o₁.val (orbitWitCorner L e u hu b₂) v) =
      cornerAct L o₂.val b₂ (orbitSummandStep L e u hu v) :=
  Subtype.ext (eval_subWitness L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← e]; rfl)
    u hu b₂.val v.val)

/-- The matrix-algebra isomorphism induced by a witness of one orbit step. -/
def orbitBeta {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g) :
    Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o₂.val) ≃+*
      Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o₁.val) :=
  ((orbitPhi L z₀ o₂).symm.toRingEquiv.trans (orbitWitCorner L e u hu)).trans
    (orbitPhi L z₀ o₁).toRingEquiv

theorem orbitBeta_apply {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g)
    (A : Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o₂.val)) :
    orbitBeta L e u hu A =
      orbitPhi L z₀ o₁ (orbitWitCorner L e u hu ((orbitPhi L z₀ o₂).symm A)) := rfl

theorem cornerAlg_algebraMap (p : PairIdx L) (r : CenterField L p) :
    algebraMap (CenterField L p) (CornerAlg L p) r = r.val := rfl

theorem orbitBeta_algebraMap {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g)
    (r : CenterField L o₂.val) :
    orbitBeta L e u hu (algebraMap (CenterField L o₂.val)
        (Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o₂.val)) r) =
      algebraMap (CenterField L o₁.val)
        (Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o₁.val))
        ((orbitSigma L e).toRingEquiv.symm r) := by
  refine (orbitBeta_apply L e u hu _).trans ?_
  refine (congrArg (fun x => orbitPhi L z₀ o₁ (orbitWitCorner L e u hu x))
    (((orbitPhi L z₀ o₂).symm.commutes r).trans (cornerAlg_algebraMap L o₂.val r))).trans ?_
  refine (congrArg (orbitPhi L z₀ o₁) ((orbitWitCorner_center L e u hu r).trans
    (cornerAlg_algebraMap L o₁.val ((orbitSigma L e).symm r)).symm)).trans ?_
  exact (orbitPhi L z₀ o₁).commutes _

theorem orbitPhiStep_kron {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g)
    (A : Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o₂.val))
    (w : Fin (orbitQ L z₀) × Fin (orbitD L z₀) → CenterField L o₁.val) :
    orbitPhiStep L e u hu (kronMap (orbitBeta L e u hu A) 1 w) =
      kronMap A 1 (orbitPhiStep L e u hu w) := by
  obtain ⟨v, rfl⟩ := (orbitCoord L z₀ o₁).surjective w
  refine (congrArg (orbitPhiStep L e u hu) ((congrArg (fun M => kronMap M 1 (orbitCoord L z₀ o₁ v))
    (orbitBeta_apply L e u hu A)).trans (orbitCoord_act L z₀ o₁ _ v).symm)).trans ?_
  refine (orbitPhiStep_coord L e u hu _).trans ?_
  refine (congrArg (orbitCoord L z₀ o₂) (orbitSummandStep_act L e u hu _ v)).trans ?_
  refine (orbitCoord_act L z₀ o₂ _ _).trans ?_
  exact congrArg₂ (fun M x => kronMap M 1 x) ((orbitPhi L z₀ o₂).apply_symm_apply A)
    (orbitPhiStep_coord L e u hu v).symm

/-- Kronecker factorization of any witness `u ∈ L.leaves.S o₁.val.1 g` in orbit coordinates. -/
theorem orbit_factor_witness {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂)
    (u : (B.CornerRing (c o₁.val.1))ˣ) (hu : u ∈ L.leaves.S o₁.val.1 g) :
    ∃ (T : (Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o₂.val))ˣ)
      (δ : (Matrix (Fin (orbitD L z₀)) (Fin (orbitD L z₀)) (CenterField L o₂.val))ˣ),
      ∀ v : SummandSub L o₁.val,
        orbitCoord L z₀ o₂ (orbitSummandStep L e u hu v) =
          (orbitSigma L e ∘ orbitCoord L z₀ o₁ v) ᵥ* (T.val ⊗ₖ δ.val) := by
  obtain ⟨T, δ, h⟩ := semilinear_kron_factor (orbitQ_pos L z₀) (orbitSigma L e).toRingEquiv
    (orbitPhiStep L e u hu) (orbitBeta L e u hu) (orbitBeta_algebraMap L e u hu)
    (orbitPhiStep_kron L e u hu)
  exact ⟨T, δ, fun v => (orbitPhiStep_coord L e u hu v).symm.trans (h _)⟩

/-- Chosen projective multiplicity matrix `δ` on each orbit step (`1` at `g = 1`). -/
def orbitDelta {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂) :
    (Matrix (Fin (orbitD L z₀)) (Fin (orbitD L z₀)) (CenterField L o₂.val))ˣ :=
  open scoped Classical in
  if g = 1 then
    1
  else
    Classical.choose (Classical.choose_spec
      (orbit_factor_witness L e (L.leaves.U o₁.val.1 g) (L.leaves.base o₁.val.1 g)))

theorem orbitDelta_one {z₀ : Z} (o : OrbitType L z₀)
    (e : (orbitAct L z₀).act o 1 = o) : (orbitDelta L e).val = 1 := by
  simp [orbitDelta]

theorem orbitDelta_ne {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂) (hg : g ≠ 1) :
    orbitDelta L e = Classical.choose (Classical.choose_spec
      (orbit_factor_witness L e (L.leaves.U o₁.val.1 g) (L.leaves.base o₁.val.1 g))) := by
  unfold orbitDelta
  exact ite_eq_right_of_eq_false _ _ (eq_false hg)

/-- A unit of the leaf algebra as a unit matrix in the orbit coordinates. -/
def orbitUnitMatrix (z₀ : Z) (o : OrbitType L z₀) (ku : (B.CornerRing (c o.val.1))ˣ)
    (hk : ku.val ∈ L.sub o.val.1) (hk' : (ku⁻¹).val ∈ L.sub o.val.1) :
    (Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o.val))ˣ :=
  Units.map (orbitPhi L z₀ o).toRingEquiv.toMonoidHom (cornerUnit L o.val ku hk hk')

theorem orbitUnitMatrix_val (z₀ : Z) (o : OrbitType L z₀) (ku : (B.CornerRing (c o.val.1))ˣ)
    (hk : ku.val ∈ L.sub o.val.1) (hk' : (ku⁻¹).val ∈ L.sub o.val.1) :
    (orbitUnitMatrix L z₀ o ku hk hk').val =
      orbitPhi L z₀ o (cornerProjection o.val.2 ⟨ku.val, hk⟩) := rfl

theorem orbit_identity_step {z₀ : Z} (o : OrbitType L z₀)
    (e : (orbitAct L z₀).act o 1 = o) (v : SummandSub L o.val) :
    orbitSummandStep L e (L.leaves.U o.val.1 1) (L.leaves.base o.val.1 1) v =
      cornerAct L o.val (cornerProjection o.val.2
        ⟨(identityUnit L o.val.1).val, identity_mem_sub L o.val.1⟩) v :=
  Subtype.ext ((eval_identity L o.val.1 v.val).trans
    (cornerAct_projection L o.val ⟨(identityUnit L o.val.1).val, identity_mem_sub L o.val.1⟩ v).symm)

theorem orbit_base_factor {z₀ : Z} {o₁ o₂ : OrbitType L z₀} {g : G}
    (e : (orbitAct L z₀).act o₁ g = o₂) :
    ∃ T : (Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o₂.val))ˣ,
      ∀ v : SummandSub L o₁.val,
        orbitCoord L z₀ o₂
            (orbitSummandStep L e (L.leaves.U o₁.val.1 g) (L.leaves.base o₁.val.1 g) v) =
          (orbitSigma L e ∘ orbitCoord L z₀ o₁ v) ᵥ* (T.val ⊗ₖ (orbitDelta L e).val) := by
  by_cases hg : g = 1
  · subst hg
    have ho : o₁ = o₂ := ((orbitAct L z₀).act_one o₁).symm.trans e
    subst ho
    refine ⟨orbitUnitMatrix L z₀ o₁ (identityUnit L o₁.val.1) (identity_mem_sub L o₁.val.1)
      (identity_inv_mem_sub L o₁.val.1), fun v => ?_⟩
    have hσid : orbitSigma L e ∘ orbitCoord L z₀ o₁ v = orbitCoord L z₀ o₁ v :=
      funext fun i => orbitSigma_one L o₁ _
    have hδ1 : (orbitDelta L e).val = 1 := orbitDelta_one L o₁ e
    refine (congrArg (orbitCoord L z₀ o₁) (orbit_identity_step L o₁ e v)).trans
      ((orbitCoord_act L z₀ o₁ _ v).trans ?_)
    refine Eq.trans ?_ (congrArg₂ (fun w D => w ᵥ* ((orbitUnitMatrix L z₀ o₁
      (identityUnit L o₁.val.1) (identity_mem_sub L o₁.val.1)
      (identity_inv_mem_sub L o₁.val.1)).val ⊗ₖ D)) hσid hδ1).symm
    rfl
  · have hspec := Classical.choose_spec
      (Classical.choose_spec (orbit_factor_witness L e (L.leaves.U o₁.val.1 g) (L.leaves.base o₁.val.1 g)))
    refine ⟨Classical.choose (orbit_factor_witness L e (L.leaves.U o₁.val.1 g) (L.leaves.base o₁.val.1 g)),
      fun v => ?_⟩
    rw [orbitDelta_ne L e hg]
    exact hspec v

theorem orbit_step_comp {z₀ : Z} {o₁ o₂ o₃ : OrbitType L z₀} {g h : G}
    (a : (orbitAct L z₀).act o₁ g = o₂) (b : (orbitAct L z₀).act o₂ h = o₃)
    (v : SummandSub L o₁.val) :
    orbitSummandStep L b (L.leaves.U o₂.val.1 h) (L.leaves.base o₂.val.1 h)
        (orbitSummandStep L a (L.leaves.U o₁.val.1 g) (L.leaves.base o₁.val.1 g) v) =
      orbitSummandStep L (chain a b) (L.leaves.U o₁.val.1 (g * h))
        (L.leaves.base o₁.val.1 (g * h))
        (cornerAct L o₁.val (cornerProjection o₁.val.2
          ⟨(productUnit L o₁.val.1 g h).val, productUnit_mem L o₁.val.1 g h⟩) v) :=
  Subtype.ext ((eval_product L (show σ.act o₁.val.1 g = o₂.val.1 by rw [← a]; rfl)
      (show σ.act o₂.val.1 h = o₃.val.1 by rw [← b]; rfl) v.val).trans
    (congrArg (B.eval _ (L.leaves.U o₁.val.1 (g * h)))
      (cornerAct_projection L o₁.val
        ⟨(productUnit L o₁.val.1 g h).val, productUnit_mem L o₁.val.1 g h⟩ v).symm))

theorem orbit_delta_mul {z₀ : Z} {o₁ o₂ o₃ : OrbitType L z₀} {g h : G}
    (a : (orbitAct L z₀).act o₁ g = o₂) (b : (orbitAct L z₀).act o₂ h = o₃) :
    ∃ c : (CenterField L o₃.val)ˣ,
      (orbitDelta L a).val.map (orbitSigma L b) * (orbitDelta L b).val =
        c.val • (orbitDelta L (chain a b)).val := by
  obtain ⟨T₁, hT₁⟩ := orbit_base_factor L a
  obtain ⟨T₂, hT₂⟩ := orbit_base_factor L b
  obtain ⟨T₁₂, hT₁₂⟩ := orbit_base_factor L (chain a b)
  let bk : CornerAlg L o₁.val := cornerProjection o₁.val.2
    ⟨(productUnit L o₁.val.1 g h).val, productUnit_mem L o₁.val.1 g h⟩
  let Kmat : (Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o₁.val))ˣ :=
    orbitUnitMatrix L z₀ o₁ (productUnit L o₁.val.1 g h) (productUnit_mem L o₁.val.1 g h)
      (productUnit_inv_mem L o₁.val.1 g h)
  have hcomp_v := orbit_step_comp L a b
  let A₁ : (Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o₃.val))ˣ :=
    Units.map (orbitSigma L b).toRingEquiv.mapMatrix.toMonoidHom T₁ * T₂
  let D₁ : (Matrix (Fin (orbitD L z₀)) (Fin (orbitD L z₀)) (CenterField L o₃.val))ˣ :=
    Units.map (orbitSigma L b).toRingEquiv.mapMatrix.toMonoidHom (orbitDelta L a) * orbitDelta L b
  let A₂ : (Matrix (Fin (orbitQ L z₀)) (Fin (orbitQ L z₀)) (CenterField L o₃.val))ˣ :=
    Units.map (orbitSigma L (chain a b)).toRingEquiv.mapMatrix.toMonoidHom Kmat * T₁₂
  let D₂ : (Matrix (Fin (orbitD L z₀)) (Fin (orbitD L z₀)) (CenterField L o₃.val))ˣ :=
    orbitDelta L (chain a b)
  have hkron : kronMap A₁.val D₁.val = kronMap A₂.val D₂.val := by
    apply LinearMap.ext
    intro w'
    let v : SummandSub L o₁.val := (orbitCoord L z₀ o₁).symm ((orbitSigma L (chain a b)).symm ∘ w')
    have hw' : orbitSigma L (chain a b) ∘ orbitCoord L z₀ o₁ v = w' := by
      funext i
      change orbitSigma L (chain a b) (orbitCoord L z₀ o₁
        ((orbitCoord L z₀ o₁).symm ((orbitSigma L (chain a b)).symm ∘ w')) i) = w' i
      rw [(orbitCoord L z₀ o₁).apply_symm_apply]
      exact (orbitSigma L (chain a b)).apply_symm_apply (w' i)
    have hL : orbitCoord L z₀ o₃ (orbitSummandStep L b (L.leaves.U o₂.val.1 h) (L.leaves.base o₂.val.1 h)
          (orbitSummandStep L a (L.leaves.U o₁.val.1 g) (L.leaves.base o₁.val.1 g) v)) =
        kronMap A₁.val D₁.val w' := by
      rw [hT₂, hT₁]
      refine (congrArg (fun x => x ᵥ* (T₂.val ⊗ₖ (orbitDelta L b).val))
        (vecMul_map_kron (orbitSigma L b).toRingEquiv _ T₁.val (orbitDelta L a).val)).trans ?_
      have hσ : (orbitSigma L b).toRingEquiv ∘ (orbitSigma L a ∘ orbitCoord L z₀ o₁ v) = w' := by
        rw [← hw']; exact funext fun i => orbitSigma_mul L a b _
      rw [hσ, Matrix.vecMul_vecMul]
      exact congrArg (w' ᵥ* ·) (Matrix.mul_kronecker_mul _ _ _ _).symm
    have hR : orbitCoord L z₀ o₃ (orbitSummandStep L (chain a b) (L.leaves.U o₁.val.1 (g * h))
          (L.leaves.base o₁.val.1 (g * h)) (cornerAct L o₁.val bk v)) =
        kronMap A₂.val D₂.val w' := by
      rw [hT₁₂, orbitCoord_act L z₀ o₁ bk v]
      change (orbitSigma L (chain a b) ∘ (orbitCoord L z₀ o₁ v ᵥ* (Kmat.val ⊗ₖ 1))) ᵥ*
        (T₁₂.val ⊗ₖ D₂.val) = _
      refine (congrArg (fun x => x ᵥ* (T₁₂.val ⊗ₖ D₂.val))
        (vecMul_map_kron (orbitSigma L (chain a b)).toRingEquiv _ Kmat.val 1)).trans ?_
      change ((orbitSigma L (chain a b)) ∘ orbitCoord L z₀ o₁ v) ᵥ* _ ᵥ* _ = _
      rw [hw', Matrix.vecMul_vecMul]
      refine (congrArg (w' ᵥ* ·) (Matrix.mul_kronecker_mul _ _ _ _).symm).trans ?_
      have h1map : (1 : Matrix (Fin (orbitD L z₀)) (Fin (orbitD L z₀)) (CenterField L o₁.val)).map
          (orbitSigma L (chain a b)).toRingEquiv = 1 := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      rw [h1map, one_mul]; rfl
    rw [← hL, ← hR, hcomp_v v]
  have hne : D₂.val ≠ 0 := by
    have : Nonempty (Fin (orbitD L z₀)) := ⟨⟨0, orbitD_pos L z₀⟩⟩
    exact D₂.ne_zero
  obtain ⟨c, _, hD⟩ := kron_scalar_unique (orbitQ_pos L z₀) hne (kronMap_matrix_ext hkron).symm
  exact ⟨c, hD⟩

end SemisimpleOrbit

end SummandCoord

end SemisimpleCase

end GI.Auxiliary.SingleExponential.Components.Synchronization
