module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Radical

@[expose] public section

/-!
# Arrow conversion, semisimple case: summand coordinates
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

/-! ## Section 5: Semisimple case (Wedderburn orbit arrows) and unified `lem::convert` -/

section SemisimpleCase

variable {F G I Z : Type} [Field F] [Group G] [Finite F]
variable {B : CenterData F G I} {σ : RightAction G Z} {c : Z → I}
variable (L : LinearLeaves B σ c)

/-- If `Ring.jacobson (L.sub z₀) = ⊥`, then `L.sub z` is semisimple for every `z : Z`. -/
theorem isSemisimple_all {z₀ : Z} (h₀ : Ring.jacobson (L.sub z₀) = ⊥) (z : Z) :
    IsSemisimpleRing (L.sub z) := by
  obtain ⟨e⟩ := L.sub_equiv_of_trans z₀ z
  have hbot : Ring.jacobson (L.sub z) = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    have hx : e.symm y ∈ Ring.jacobson (L.sub z₀) :=
      (ringEquiv_jacobson e.symm y).mpr hy
    rw [h₀] at hx
    have h0 : e.symm y = 0 := hx
    exact e.symm.injective (h0.trans (map_zero e.symm).symm)
  let _ : Finite (L.sub z) := Finite.of_injective Subtype.val Subtype.val_injective
  exact GI.Auxiliary.Residue.semisimple_of_zero hbot

/-- Equivariant step equality in `I` induced by `e : σ.act z g = w`. -/
theorem stepOf (L : LinearLeaves B σ c) {z w : Z} {g : G} (e : σ.act z g = w) :
    B.ρ.act (c z) g = c w := by
  rw [← e, L.leaves.equivariance]

theorem identity_mem_sub (z : Z) :
    (L.leaves.U z 1 * (B.motion.unit (c z))⁻¹).val ∈ L.sub z := by
  have hinv := Projection.inverse_mem (L.leaves.K z) (L.leaves.identity z)
  have heq : ((B.motion.unit (c z) * (L.leaves.U z 1)⁻¹)⁻¹).val =
      (L.leaves.U z 1 * (B.motion.unit (c z))⁻¹).val := by
    simp [_root_.mul_inv_rev]
  rw [heq] at hinv
  exact (L.mem_sub_iff z _).mpr hinv

theorem identity_inv_mem_sub (z : Z) :
    ((L.leaves.U z 1 * (B.motion.unit (c z))⁻¹)⁻¹).val ∈ L.sub z := by
  have heq : ((L.leaves.U z 1 * (B.motion.unit (c z))⁻¹)⁻¹).val =
      (B.motion.unit (c z) * (L.leaves.U z 1)⁻¹).val := by
    simp [_root_.mul_inv_rev]
  rw [heq]
  exact (L.mem_sub_iff z _).mpr (L.leaves.identity z)

/-- Transport of `L.sub` along any witness `u ∈ L.leaves.S z g`, parameterized by `e : σ.act z g = w`. -/
def subWitness {z w : Z} {g : G} (e : σ.act z g = w)
    (u : (B.CornerRing (c z))ˣ) (hu : u ∈ L.leaves.S z g) :
    L.sub w ≃+* L.sub z := by
  subst e
  exact {
    toFun := fun x => ⟨u.val * B.motion.pull (L.leaves.step z g) x.val * (u⁻¹).val, by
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

/-- Canonical transport `L.sub w ≃+* L.sub z` using the base witness `L.leaves.U z g`. -/
def subStep {z w : Z} {g : G} (e : σ.act z g = w) : L.sub w ≃+* L.sub z :=
  subWitness L e (L.leaves.U z g) (L.leaves.base z g)

theorem eval_subWitness {z w : Z} {g : G} (e : σ.act z g = w)
    (u : (B.CornerRing (c z))ˣ) (hu : u ∈ L.leaves.S z g)
    (y : L.sub w) (v : B.P (c z)) :
    B.eval (stepOf L e) u ((subWitness L e u hu y).val.unop v) =
      y.val.unop (B.eval (stepOf L e) u v) := by
  subst e
  exact B.eval_conj (L.leaves.step z g) u y.val v

theorem eval_subWitness_symm {z w : Z} {g : G} (e : σ.act z g = w)
    (u : (B.CornerRing (c z))ˣ) (hu : u ∈ L.leaves.S z g)
    (x : L.sub z) (v : B.P (c z)) :
    B.eval (stepOf L e) u (x.val.unop v) =
      ((subWitness L e u hu).symm x).val.unop (B.eval (stepOf L e) u v) := by
  have h := eval_subWitness L e u hu ((subWitness L e u hu).symm x) v
  rwa [(subWitness L e u hu).apply_symm_apply] at h

/-- On central elements of `L.sub z`, `(subWitness L e u hu).symm` is independent of `u ∈ S z g`. -/
theorem subWitness_symm_central {z w : Z} {g : G} (e : σ.act z g = w)
    (u : (B.CornerRing (c z))ˣ) (hu : u ∈ L.leaves.S z g)
    {x : L.sub z} (hx : ∀ y : L.sub z, x * y = y * x) :
    (subWitness L e u hu).symm x = (subStep L e).symm x := by
  have hk : (u * (L.leaves.U z g)⁻¹).val ∈ L.sub z := (L.mem_sub_iff z _).mpr hu
  let k : L.sub z := ⟨(u * (L.leaves.U z g)⁻¹).val, hk⟩
  have hu_eq : u = (u * (L.leaves.U z g)⁻¹) * L.leaves.U z g := by simp [mul_assoc]
  apply Subtype.ext
  apply unop_injective
  apply LinearMap.ext
  intro v'
  let S := B.eval (stepOf L e) u
  obtain ⟨v, rfl⟩ := S.toAddEquiv.surjective v'
  have h1 : ((subWitness L e u hu).symm x).val.unop (S v) = S (x.val.unop v) :=
    (eval_subWitness_symm L e u hu x v).symm
  have hS : ∀ a, S a = B.eval (stepOf L e) (L.leaves.U z g) (k.val.unop a) := fun a => by
    change B.eval (stepOf L e) u a = _
    conv_lhs => rw [hu_eq]
    exact B.eval_mul_left (stepOf L e) (u * (L.leaves.U z g)⁻¹) (L.leaves.U z g) a
  have hcomm : k.val.unop (x.val.unop v) = x.val.unop (k.val.unop v) := by
    have hkx : (x * k).val = (k * x).val := congrArg Subtype.val (hx k)
    exact LinearMap.congr_fun (congrArg unop hkx) v
  rw [h1, hS (x.val.unop v), hcomm, eval_subWitness_symm L e (L.leaves.U z g) (L.leaves.base z g) x,
    ← hS v]
  rfl

/-- At `g = 1`, `(subStep L (σ.act_one z)).symm` fixes every central element of `L.sub z`. -/
theorem subStep_symm_one_central (z : Z)
    {x : L.sub z} (hx : ∀ y : L.sub z, x * y = y * x) :
    (subStep L (σ.act_one z)).symm x = x := by
  have hk : (L.leaves.U z 1 * (B.motion.unit (c z))⁻¹).val ∈ L.sub z := identity_mem_sub L z
  let k : L.sub z := ⟨(L.leaves.U z 1 * (B.motion.unit (c z))⁻¹).val, hk⟩
  have hu_eq : L.leaves.U z 1 = (L.leaves.U z 1 * (B.motion.unit (c z))⁻¹) * B.motion.unit (c z) := by
    simp [mul_assoc]
  let S := B.eval (stepOf L (σ.act_one z)) (L.leaves.U z 1)
  have hS : ∀ a, S a = k.val.unop a := fun a => by
    change B.eval (B.ρ.act_one (c z)) (L.leaves.U z 1) a = k.val.unop a
    rw [hu_eq, B.eval_mul_left, B.eval_unit]
  apply Subtype.ext
  apply unop_injective
  apply LinearMap.ext
  intro v'
  obtain ⟨v, rfl⟩ := S.toAddEquiv.surjective v'
  have h1 : ((subStep L (σ.act_one z)).symm x).val.unop (S v) = S (x.val.unop v) :=
    (eval_subWitness_symm L (σ.act_one z) (L.leaves.U z 1) (L.leaves.base z 1) x v).symm
  have hcomm : k.val.unop (x.val.unop v) = x.val.unop (k.val.unop v) := by
    have hkx : (x * k).val = (k * x).val := congrArg Subtype.val (hx k)
    exact LinearMap.congr_fun (congrArg unop hkx) v
  rw [h1, hS (x.val.unop v), hcomm, ← hS v]

/-- Composition of central transports is exact (no cocycle defect on the center). -/
theorem subStep_symm_mul_central {z₁ z₂ z₃ : Z} {g h : G}
    (e₁ : σ.act z₁ g = z₂) (e₂ : σ.act z₂ h = z₃)
    {x : L.sub z₁} (hx : ∀ y : L.sub z₁, x * y = y * x) :
    (subStep L e₂).symm ((subStep L e₁).symm x) = (subStep L (chain e₁ e₂)).symm x := by
  subst e₁
  have hprod : (B.motion.mul (L.leaves.step z₁ g) (L.leaves.step (σ.act z₁ g) h)
      (L.leaves.U z₁ g) (L.leaves.U (σ.act z₁ g) h) * (L.leaves.U z₁ (g * h))⁻¹).val ∈ L.sub z₁ :=
    (L.mem_sub_iff z₁ _).mpr (L.leaves.product z₁ g h)
  let k_unit := B.motion.mul (L.leaves.step z₁ g) (L.leaves.step (σ.act z₁ g) h)
      (L.leaves.U z₁ g) (L.leaves.U (σ.act z₁ g) h) * (L.leaves.U z₁ (g * h))⁻¹
  let k : L.sub z₁ := ⟨k_unit.val, hprod⟩
  have hm_eq : B.motion.mul (L.leaves.step z₁ g) (L.leaves.step (σ.act z₁ g) h)
      (L.leaves.U z₁ g) (L.leaves.U (σ.act z₁ g) h) = k_unit * L.leaves.U z₁ (g * h) := by
    simp [k_unit, mul_assoc]
  let S := B.eval (stepOf L (chain (rfl : σ.act z₁ g = σ.act z₁ g) e₂))
    (B.motion.mul (L.leaves.step z₁ g) (L.leaves.step (σ.act z₁ g) h)
      (L.leaves.U z₁ g) (L.leaves.U (σ.act z₁ g) h))
  have hS1 : ∀ a, S a =
      B.eval (stepOf L e₂) (L.leaves.U (σ.act z₁ g) h)
        (B.eval (stepOf L (rfl : σ.act z₁ g = σ.act z₁ g)) (L.leaves.U z₁ g) a) := fun a => by
    subst e₂
    exact B.eval_mul (L.leaves.step z₁ g) (L.leaves.step (σ.act z₁ g) h)
      (L.leaves.U z₁ g) (L.leaves.U (σ.act z₁ g) h) a
  have hS2 : ∀ a, S a =
      B.eval (stepOf L (chain (rfl : σ.act z₁ g = σ.act z₁ g) e₂)) (L.leaves.U z₁ (g * h))
        (k.val.unop a) := fun a => by
    change B.eval _ _ a = _
    conv_lhs => rw [hm_eq]
    exact B.eval_mul_left _ k_unit (L.leaves.U z₁ (g * h)) a
  apply Subtype.ext
  apply unop_injective
  apply LinearMap.ext
  intro v'
  obtain ⟨v, rfl⟩ := S.toAddEquiv.surjective v'
  have h1 : ((subStep L e₂).symm ((subStep L (rfl : σ.act z₁ g = σ.act z₁ g)).symm x)).val.unop
      (S v) = S (x.val.unop v) := by
    rw [hS1 v, hS1 (x.val.unop v),
      eval_subWitness_symm L (rfl : σ.act z₁ g = σ.act z₁ g) (L.leaves.U z₁ g) (L.leaves.base z₁ g),
      eval_subWitness_symm L e₂ (L.leaves.U (σ.act z₁ g) h) (L.leaves.base (σ.act z₁ g) h)]
    rfl
  have h2 : ((subStep L (chain (rfl : σ.act z₁ g = σ.act z₁ g) e₂)).symm x).val.unop (S v) =
      S (x.val.unop v) := by
    have hcomm : k.val.unop (x.val.unop v) = x.val.unop (k.val.unop v) := by
      have hkx : (x * k).val = (k * x).val := congrArg Subtype.val (hx k)
      exact LinearMap.congr_fun (congrArg unop hkx) v
    rw [hS2 v, hS2 (x.val.unop v), hcomm]
    exact (eval_subWitness_symm L (chain (rfl : σ.act z₁ g = σ.act z₁ g) e₂)
      (L.leaves.U z₁ (g * h)) (L.leaves.base z₁ (g * h)) x (k.val.unop v)).symm
  rw [h1, h2]

/-- Scalar compatibility: `(subStep L e).symm` sends `K_{c z}`-scalars to `K_{c w}`-scalars
via `B.γ (stepOf L e)`. -/
theorem subStep_symm_algebraMap {z w : Z} {g : G} (e : σ.act z g = w) (r : B.K (c z)) :
    (subStep L e).symm (algebraMap (B.K (c z)) (L.sub z) r) =
      algebraMap (B.K (c w)) (L.sub w) (B.γ (stepOf L e) r) := by
  let S := B.eval (stepOf L e) (L.leaves.U z g)
  apply Subtype.ext
  apply unop_injective
  apply LinearMap.ext
  intro v'
  obtain ⟨v, rfl⟩ := S.toAddEquiv.surjective v'
  have h1 : ((subStep L e).symm (algebraMap (B.K (c z)) (L.sub z) r)).val.unop (S v) =
      S ((algebraMap (B.K (c z)) (L.sub z) r).val.unop v) :=
    (eval_subWitness_symm L e (L.leaves.U z g) (L.leaves.base z g) _ v).symm
  rw [h1]
  change S (r • v) = (B.γ (stepOf L e) r) • S v
  exact S.map_smul r v

/-- Pairs `(z, a)` where `a` is a primitive central idempotent of `L.sub z`. -/
abbrev PairIdx := Σ z : Z, Label (L.sub z)

/-- Transport a primitive central idempotent along `e : σ.act z g = w`. -/
def labelTransport {z w : Z} {g : G} (e : σ.act z g = w) (a : Label (L.sub z)) :
    Label (L.sub w) :=
  ⟨(subStep L e).symm a.val, a.property.map (subStep L e).symm⟩

theorem pairIdx_eq_of_step {z w : Z} {g : G} (e : σ.act z g = w)
    (a : Label (L.sub z)) (b : Label (L.sub w))
    (h : (subStep L e).symm a.val = b.val) :
    (⟨σ.act z g, labelTransport L rfl a⟩ : PairIdx L) = ⟨w, b⟩ := by
  subst e
  exact congrArg (Sigma.mk _) (Subtype.ext h)

/-- Genuine right `G`-action on `PairIdx L` transporting primitive central idempotents. -/
def pairAct : RightAction G (PairIdx L) where
  act p g := ⟨σ.act p.1 g, labelTransport L rfl p.2⟩
  act_one p := by
    rcases p with ⟨z, a⟩
    exact pairIdx_eq_of_step L (σ.act_one z) a a (subStep_symm_one_central L z a.property.2.1)
  act_mul p g h := by
    rcases p with ⟨z, a⟩
    exact pairIdx_eq_of_step L (chain (rfl : σ.act z g = σ.act z g)
        (rfl : σ.act (σ.act z g) h = σ.act (σ.act z g) h)) a
      (labelTransport L rfl (labelTransport L rfl a))
      (subStep_symm_mul_central L (rfl : σ.act z g = σ.act z g)
        (rfl : σ.act (σ.act z g) h = σ.act (σ.act z g) h) a.property.2.1).symm

section SummandCoord

/-- Abstract ring isomorphism between corners induced by a ring isomorphism matching labels. -/
def cornerEquivOfRingEquiv {A₁ A₂ : Type*} [Ring A₁] [Ring A₂]
    (f : A₁ ≃+* A₂) (a₁ : Label A₁) (a₂ : Label A₂) (hfa : f a₁.val = a₂.val) :
    Corner a₁ ≃+* Corner a₂ where
  toFun x := ⟨f x.val, (Subsemigroup.mem_corner_iff a₂.property.1).mpr (by
    have hx := (Subsemigroup.mem_corner_iff a₁.property.1).mp x.property
    exact ⟨by rw [← hfa, ← f.map_mul, hx.1], by rw [← hfa, ← f.map_mul, hx.2]⟩)⟩
  invFun y := ⟨f.symm y.val, (Subsemigroup.mem_corner_iff a₁.property.1).mpr (by
    have hy := (Subsemigroup.mem_corner_iff a₂.property.1).mp y.property
    have hfa' : f.symm a₂.val = a₁.val := by rw [← hfa, f.symm_apply_apply]
    exact ⟨by rw [← hfa', ← f.symm.map_mul, hy.1], by rw [← hfa', ← f.symm.map_mul, hy.2]⟩)⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (f.map_mul x.val y.val)
  map_add' x y := Subtype.ext (f.map_add x.val y.val)

/-- Abstract ring isomorphism between centers induced by a ring isomorphism of corners. -/
def centerEquivOfCornerEquiv {K₁ K₂ A₁ A₂ : Type*} [Field K₁] [Field K₂]
    [Ring A₁] [Ring A₂] [Algebra K₁ A₁] [Algebra K₂ A₂]
    (a₁ : Label A₁) (a₂ : Label A₂) (cs : Corner a₁ ≃+* Corner a₂) :
    Subalgebra.center K₁ (Corner a₁) ≃+* Subalgebra.center K₂ (Corner a₂) where
  toFun x := ⟨cs x.val, Subalgebra.mem_center_iff.mpr fun y => by
    obtain ⟨x', rfl⟩ := cs.surjective y
    rw [← cs.map_mul, ← cs.map_mul]
    exact congrArg cs (Subalgebra.mem_center_iff.mp x.property x')⟩
  invFun y := ⟨cs.symm y.val, Subalgebra.mem_center_iff.mpr fun x => by
    obtain ⟨y', rfl⟩ := cs.symm.surjective x
    rw [← cs.symm.map_mul, ← cs.symm.map_mul]
    exact congrArg cs.symm (Subalgebra.mem_center_iff.mp y.property y')⟩
  left_inv x := Subtype.ext (cs.symm_apply_apply x.val)
  right_inv y := Subtype.ext (cs.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (cs.map_mul x.val y.val)
  map_add' x y := Subtype.ext (cs.map_add x.val y.val)

/-- Every element in the center of `Corner a` is central in the ambient ring `A`. -/
theorem corner_center_central {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (a : Label A) (x : Subalgebra.center K (Corner a)) (y : A) :
    x.val.val * y = y * x.val.val := by
  have hmem := (Subsemigroup.mem_corner_iff a.property.1).mp x.val.property
  let y' : Corner a := cornerProjection a y
  have hc : x.val * y' = y' * x.val := (Subalgebra.mem_center_iff.mp x.property y').symm
  have hcv : x.val.val * (y * a.val) = (y * a.val) * x.val.val := congrArg Subtype.val hc
  calc
    x.val.val * y = (x.val.val * a.val) * y := by rw [hmem.2]
    _ = x.val.val * (y * a.val) := by rw [mul_assoc, a.property.2.1 y]
    _ = (y * a.val) * x.val.val := hcv
    _ = y * x.val.val := by rw [mul_assoc, hmem.1]

/-- Center field `E_p` of the simple corner `Corner p.2` (defined as a `def` so typeclass
synthesis indexes on `CenterField` rather than `Subtype`). -/
def CenterField (p : PairIdx L) : Type :=
  Subalgebra.center (B.K (c p.1)) (Corner p.2)

/-- Corner algebra `Corner p.2` wrapped as a `def` for fast typeclass indexing. -/
def CornerAlg (p : PairIdx L) : Type :=
  Corner p.2

/-- Summand `P_p = range (a.unop) ≤ P (c p.1)` wrapped as a `def` for fast typeclass indexing. -/
def SummandSub (p : PairIdx L) : Type :=
  LinearMap.range p.2.val.val.unop

theorem mem_summandSub_iff (p : PairIdx L) (v : B.P (c p.1)) :
    v ∈ LinearMap.range p.2.val.val.unop ↔ p.2.val.val.unop v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    have hid : (p.2.val * p.2.val).val = p.2.val.val := congrArg Subtype.val p.2.property.1.eq
    exact LinearMap.congr_fun (congrArg unop hid) w
  · intro hv
    exact ⟨v, hv⟩

local instance instSubFinite (z : Z) : Finite (L.sub z) :=
  Finite.of_injective Subtype.val Subtype.val_injective

@[instance_reducible]
def cornerAlgRing (p : PairIdx L) : Ring (CornerAlg L p) :=
  inferInstanceAs (Ring (Corner p.2))

theorem cornerAlgFinite (p : PairIdx L) : Finite (CornerAlg L p) :=
  inferInstanceAs (Finite (Corner p.2))

theorem centerFieldFinite (p : PairIdx L) : Finite (CenterField L p) :=
  Finite.of_injective (fun x : Subalgebra.center (B.K (c p.1)) (Corner p.2) => x.val)
    Subtype.val_injective

@[instance_reducible]
def summandAddCommGroup (p : PairIdx L) : AddCommGroup (SummandSub L p) :=
  inferInstanceAs (AddCommGroup (LinearMap.range p.2.val.val.unop))

@[instance_reducible]
def summandModuleK (p : PairIdx L) :
    @Module (B.K (c p.1)) (SummandSub L p) _ (summandAddCommGroup L p).toAddCommMonoid :=
  inferInstanceAs (Module (B.K (c p.1)) (LinearMap.range p.2.val.val.unop))

theorem summandFinite (p : PairIdx L) : Finite (SummandSub L p) :=
  Finite.of_injective (fun v : LinearMap.range p.2.val.val.unop => v.val) Subtype.val_injective

local instance (p : PairIdx L) : Ring (CornerAlg L p) := cornerAlgRing L p
local instance (p : PairIdx L) : Finite (CornerAlg L p) := cornerAlgFinite L p
local instance (p : PairIdx L) : Finite (CenterField L p) := centerFieldFinite L p
local instance (p : PairIdx L) : AddCommGroup (SummandSub L p) := summandAddCommGroup L p
local instance (p : PairIdx L) : Module (B.K (c p.1)) (SummandSub L p) := summandModuleK L p
local instance (p : PairIdx L) : Finite (SummandSub L p) := summandFinite L p

/-- Right action of `CornerAlg L p` on `SummandSub L p`. -/
def cornerAct (p : PairIdx L) (b : CornerAlg L p) (v : SummandSub L p) : SummandSub L p :=
  ⟨b.val.val.unop v.val, (mem_summandSub_iff L p _).mpr (by
    have hba : (b.val * p.2.val).val = b.val.val :=
      congrArg Subtype.val ((Subsemigroup.mem_corner_iff p.2.property.1).mp b.property).2
    exact LinearMap.congr_fun (congrArg unop hba) v.val)⟩

theorem cornerAct_one (p : PairIdx L) (v : SummandSub L p) :
    cornerAct L p 1 v = v :=
  Subtype.ext ((mem_summandSub_iff L p v.val).mp v.property)

theorem cornerAct_mul (p : PairIdx L) (b₁ b₂ : CornerAlg L p) (v : SummandSub L p) :
    cornerAct L p (b₁ * b₂) v = cornerAct L p b₂ (cornerAct L p b₁ v) :=
  Subtype.ext rfl

theorem cornerAct_add_left (p : PairIdx L) (b₁ b₂ : CornerAlg L p) (v : SummandSub L p) :
    cornerAct L p (b₁ + b₂) v = cornerAct L p b₁ v + cornerAct L p b₂ v :=
  Subtype.ext rfl

theorem cornerAct_add_right (p : PairIdx L) (b : CornerAlg L p) (v w : SummandSub L p) :
    cornerAct L p b (v + w) = cornerAct L p b v + cornerAct L p b w :=
  Subtype.ext (map_add _ v.val w.val)

theorem cornerAct_zero_left (p : PairIdx L) (v : SummandSub L p) :
    cornerAct L p 0 v = 0 :=
  Subtype.ext rfl

theorem cornerAct_sum_left {ι : Type*} [DecidableEq ι] (p : PairIdx L) (s : Finset ι)
    (f : ι → CornerAlg L p) (v : SummandSub L p) :
    ∑ i ∈ s, cornerAct L p (f i) v = cornerAct L p (∑ i ∈ s, f i) v := by
  induction s using Finset.induction_on with
  | empty => simp [cornerAct_zero_left]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, cornerAct_add_left]

theorem summand_nontrivial (p : PairIdx L) : Nontrivial (SummandSub L p) := by
  have hne : p.2.val.val ≠ 0 := fun h => p.2.property.2.2.1 (Subtype.ext h)
  have hne' : p.2.val.val.unop ≠ 0 := fun h => hne (unop_injective h)
  obtain ⟨v, hv⟩ : ∃ v : B.P (c p.1), p.2.val.val.unop v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne' (LinearMap.ext hall)
  exact ⟨⟨⟨p.2.val.val.unop v, ⟨v, rfl⟩⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩

theorem base_label_nonempty (z₀ : Z) : Nonempty (Label (L.sub z₀)) := by
  have h1_ne_0 : (1 : L.sub z₀) ≠ 0 := by
    intro h
    have h10 : (1 : B.CornerRing (c z₀)) = 0 := congrArg Subtype.val h
    have hnt : Nontrivial (B.P (c z₀)) := Module.nontrivial_of_finrank_pos (B.pos (c z₀))
    obtain ⟨v, hv⟩ := exists_ne (0 : B.P (c z₀))
    exact hv (by simpa using LinearMap.congr_fun (congrArg unop h10) v)
  obtain ⟨xs, hxs⟩ := label_sum (1 : L.sub z₀) (by exact one_mul 1) (fun x => by simp)
  cases xs with
  | nil => simp at hxs; exact absurd hxs.symm h1_ne_0
  | cons a _ => exact ⟨a⟩

def baseLabel (z₀ : Z) : Label (L.sub z₀) :=
  Classical.choice (base_label_nonempty L z₀)

/-- Distributivity of `vecMul` by a Kronecker product across a field isomorphism. -/
theorem vecMul_map_kron {K₁ K₂ : Type*} [Field K₁] [Field K₂] {q d : ℕ}
    (f : K₁ ≃+* K₂) (w : Fin q × Fin d → K₁)
    (A : Matrix (Fin q) (Fin q) K₁) (D : Matrix (Fin d) (Fin d) K₁) :
    f ∘ (w ᵥ* (A ⊗ₖ D)) = (f ∘ w) ᵥ* (A.map f ⊗ₖ D.map f) := by
  ext ⟨s, y⟩
  simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.map_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, map_mul]
end SummandCoord

end SemisimpleCase

end GI.Auxiliary.SingleExponential.Components.Synchronization
