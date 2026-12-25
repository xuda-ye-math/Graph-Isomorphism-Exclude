module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Bridge.Inner
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Def

@[expose] public section

/-!
# Center spaces for a motion on finite simple algebras

Every finite simple algebra is a matrix algebra over a finite extension
field. Choosing such coordinates at every label turns a motion on simple
algebras into a family of center spaces: the pullbacks induce genuinely
composing isomorphisms of the coefficient fields and are realized by
semilinear bijections of the coordinate spaces. The twists and identity
units of the resulting model differ from the transported ones only by
central units. Consequently a leaf family whose kernels contain the
centers is transported to the model, together with its source and target
cosets.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Bridge

open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.FiniteAlgebra GI.Position.Batches Matrix MulOpposite Module

section Units

variable {R : Type*} [Ring R]

theorem central_of_conj (T t : Rˣ) {Y Z : R} (h1 : Y * T.val = T.val * Z)
    (h2 : Y * t.val = t.val * Z) : Z * (t⁻¹ * T).val = (t⁻¹ * T).val * Z := by
  have h3 : (t⁻¹).val * Y = Z * (t⁻¹).val :=
    calc (t⁻¹).val * Y = (t⁻¹).val * (Y * t.val) * (t⁻¹).val := by
          rw [mul_assoc, Units.mul_inv_cancel_right]
      _ = (t⁻¹).val * (t.val * Z) * (t⁻¹).val := by rw [h2]
      _ = Z * (t⁻¹).val := by rw [Units.inv_mul_cancel_left]
  rw [Units.val_mul, ← mul_assoc, ← h3, mul_assoc, h1, mul_assoc]

theorem inv_central (u : Rˣ) (h : ∀ y, y * u.val = u.val * y) (y : R) :
    y * (u⁻¹).val = (u⁻¹).val * y :=
  calc y * (u⁻¹).val = (u⁻¹).val * (u.val * y) * (u⁻¹).val := by
        rw [Units.inv_mul_cancel_left]
    _ = (u⁻¹).val * (y * u.val) * (u⁻¹).val := by rw [h y]
    _ = (u⁻¹).val * y := by rw [← mul_assoc, Units.mul_inv_cancel_right]

end Units

section MotionCenter

variable {F : Type*} [Field F] {G I : Type*} [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] (M : Motion F ρ C)

theorem pull_congr {i j : I} {g g' : G} (h : g = g') (p : ρ.act i g = j)
    (p' : ρ.act i g' = j) : M.pull p = M.pull p' := by
  subst h
  rfl

theorem pull_central {i j : I} {g : G} (p : ρ.act i g = j) {z : C j}
    (hz : ∀ y, y * z = z * y) (y : C i) : y * M.pull p z = M.pull p z * y := by
  obtain ⟨y, rfl⟩ := (M.pull p).surjective y
  rw [← map_mul, ← map_mul, hz]

/-- On central elements pullbacks compose exactly. -/
theorem pull_comp_central {i j k : I} {g h : G} (p : ρ.act i g = j) (q : ρ.act j h = k)
    {z : C k} (hz : ∀ y, y * z = z * y) :
    M.pull p (M.pull q z) = M.pull (chain p q) z := by
  have h1 := M.pull_comp p q z
  rw [pull_central M (chain p q) hz] at h1
  exact (M.twist p q).isUnit.mul_left_injective h1

/-- The pullback along the identity fixes central elements. -/
theorem pull_one_central (i : I) {z : C i} (hz : ∀ y, y * z = z * y) :
    M.pull (ρ.act_one i) z = z := by
  have h := pull_comp_central M (ρ.act_one i) (ρ.act_one i) hz
  rw [pull_congr M (mul_one 1) (chain (ρ.act_one i) (ρ.act_one i)) (ρ.act_one i)] at h
  exact (M.pull (ρ.act_one i)).injective h

end MotionCenter

section Coordinates

variable (F : Type) [Field F] [Finite F]

/-- Matrix coordinates of an algebra over a finite extension field. -/
structure Coordinates (C : Type) [Ring C] [Algebra F C] where
  K : Type
  [field : Field K]
  [algebra : Algebra F K]
  [finite : Finite K]
  q : ℕ
  [pos : NeZero q]
  φ : C ≃ₐ[F] Matrix (Fin q) (Fin q) K

attribute [instance] Coordinates.field Coordinates.algebra Coordinates.finite Coordinates.pos

theorem exists_coordinates (C : Type) [Ring C] [Algebra F C] [Finite C] [IsSimpleRing C] :
    Nonempty (Coordinates F C) := by
  let E := Subalgebra.center F C
  let fE : Field E := simpleCenterField
  let aE : Algebra E C := E.val.toAlgebra' fun x y => x.property.comm y
  obtain ⟨q, hq, ⟨e⟩⟩ := simple_matrix_equiv (K := F) (B := C)
  let aF : Algebra F E := Subalgebra.algebra (Subalgebra.center F C)
  have : Finite E := Finite.of_injective Subtype.val Subtype.val_injective
  have : NeZero q := ⟨hq.ne'⟩
  let φ : C ≃ₐ[F] Matrix (Fin q) (Fin q) E :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun r => e.commutes (algebraMap F E r))
  exact ⟨{ K := E, q := q, φ := φ }⟩

variable {I : Type} (C : I → Type) [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    [∀ i, Finite (C i)] [∀ i, IsSimpleRing (C i)]

/-- Chosen matrix coordinates at every label. -/
def coords (i : I) : Coordinates F (C i) := Classical.choice (exists_coordinates F (C i))

/-- The coefficient field at a label. -/
abbrev CK (i : I) : Type := (coords F C i).K

/-- The matrix degree at a label. -/
abbrev cq (i : I) : ℕ := (coords F C i).q

/-- The coordinate isomorphism at a label. -/
abbrev cφ (i : I) : C i ≃ₐ[F] Matrix (Fin (cq F C i)) (Fin (cq F C i)) (CK F C i) :=
  (coords F C i).φ

end Coordinates

section Model

variable {F G I : Type} [Field F] [Finite F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] [∀ i, Finite (C i)]
    [∀ i, IsSimpleRing (C i)] (M : Motion F ρ C)

/-- A pullback in matrix coordinates. -/
def matPull {i j : I} {g : G} (p : ρ.act i g = j) :
    Matrix (Fin (cq F C j)) (Fin (cq F C j)) (CK F C j) ≃ₐ[F]
      Matrix (Fin (cq F C i)) (Fin (cq F C i)) (CK F C i) :=
  (cφ F C j).symm.trans ((M.pull p).trans (cφ F C i))

theorem matPull_apply {i j : I} {g : G} (p : ρ.act i g = j) (x : C j) :
    matPull M p (cφ F C j x) = cφ F C i (M.pull p x) := by
  simp [matPull]

/-- The central embedding of the coefficient field. -/
def emb (i : I) (c : CK F C i) : C i := (cφ F C i).symm (scalar _ c)

theorem cφ_emb (i : I) (c : CK F C i) : cφ F C i (emb (F := F) (C := C) i c) = scalar _ c :=
  (cφ F C i).apply_symm_apply _

theorem emb_central (i : I) (c : CK F C i) (y : C i) :
    y * emb (F := F) (C := C) i c = emb (F := F) (C := C) i c * y := by
  apply (cφ F C i).injective
  rw [map_mul, map_mul, cφ_emb]
  exact (scalar_commute c (fun r => Commute.all c r) _).symm.eq

theorem emb_injective (i : I) : Function.Injective (emb (F := F) (C := C) i) := fun _ _ h =>
  scalar_inj.mp ((cφ F C i).symm.injective h)

/-- The isomorphism of coefficient fields induced by a pullback. -/
def gamma {i j : I} {g : G} (p : ρ.act i g = j) : CK F C i ≃ₐ[F] CK F C j :=
  AlgEquiv.ofRingEquiv (f := (scalarEquiv (matPull M p).toRingEquiv).symm) (fun r =>
    (RingEquiv.symm_apply_eq _).mpr
      (scalarEquiv_eq (matPull M p).toRingEquiv ((matPull M p).commutes r)).symm)

theorem matPull_scalar {i j : I} {g : G} (p : ρ.act i g = j) (c : CK F C j) :
    matPull M p (scalar _ c) = scalar _ ((gamma M p).symm c) :=
  scalarEquiv_spec (matPull M p).toRingEquiv c

theorem gamma_spec {i j : I} {g : G} (p : ρ.act i g = j) (c : CK F C i) :
    M.pull p (emb (F := F) (C := C) j (gamma M p c)) = emb (F := F) (C := C) i c := by
  apply (cφ F C i).injective
  rw [← matPull_apply, cφ_emb, cφ_emb, matPull_scalar, AlgEquiv.symm_apply_apply]

theorem gamma_one (i : I) (x : CK F C i) : gamma M (ρ.act_one i) x = x := by
  apply emb_injective (F := F) (C := C) i
  have h := gamma_spec M (ρ.act_one i) x
  rwa [pull_one_central M i (emb_central i _)] at h

theorem gamma_mul {i j k : I} {g h : G} (a : ρ.act i g = j) (b : ρ.act j h = k)
    (x : CK F C i) : gamma M b (gamma M a x) = gamma M (chain a b) x := by
  apply emb_injective (F := F) (C := C) k
  apply (M.pull (chain a b)).injective
  rw [← pull_comp_central M a b (emb_central k _), gamma_spec, gamma_spec, gamma_spec]

include M in
theorem degree {i j : I} {g : G} (p : ρ.act i g = j) : cq F C i = cq F C j :=
  degree_eq (gamma M p).toRingEquiv (matPull M p).toRingEquiv

theorem lift_exists {i j : I} {g : G} (p : ρ.act i g = j) :
    ∃ ℓ : SemilinearEquiv (gamma M p).toRingEquiv (Fin (cq F C i) → CK F C i)
        (Fin (cq F C j) → CK F C j),
      ∀ A v, ℓ (v ᵥ* matPull M p A) = ℓ v ᵥ* A :=
  semilinear_inner (gamma M p).toRingEquiv (finCongr (degree M p)) (matPull M p).toRingEquiv
    fun c => matPull_scalar M p c

/-- The semilinear bijection of coordinate spaces realizing a pullback. -/
def lift {i j : I} {g : G} (p : ρ.act i g = j) :
    SemilinearEquiv (gamma M p).toRingEquiv (Fin (cq F C i) → CK F C i)
      (Fin (cq F C j) → CK F C j) :=
  Classical.choose (lift_exists M p)

theorem lift_spec {i j : I} {g : G} (p : ρ.act i g = j)
    (A : Matrix (Fin (cq F C j)) (Fin (cq F C j)) (CK F C j)) (v : Fin (cq F C i) → CK F C i) :
    lift M p (v ᵥ* matPull M p A) = lift M p v ᵥ* A :=
  Classical.choose_spec (lift_exists M p) A v

/-- The center spaces of a motion on finite simple algebras. -/
def centerData : CenterData F G I where
  ρ := ρ
  K := fun i => CK F C i
  P := fun i => Fin (cq F C i) → CK F C i
  pos := fun i => by
    rw [Module.finrank_fin_fun]
    exact Nat.pos_of_ne_zero (NeZero.ne _)
  γ := fun p => gamma M p
  γ_one := gamma_one M
  γ_mul := fun a b x => gamma_mul M a b x
  lift := fun p => lift M p

/-- The coordinate isomorphism onto the row endomorphisms of the center space. -/
def corner (i : I) : C i ≃ₐ[F] (centerData M).CornerRing i :=
  AlgEquiv.ofRingEquiv (f := (cφ F C i).toRingEquiv.trans rowRing) (fun r =>
    unop_injective (LinearMap.ext fun (v : Fin (cq F C i) → CK F C i) => by
      change (rowRing (cφ F C i (algebraMap F (C i) r))).unop v = algebraMap F (CK F C i) r • v
      rw [AlgEquiv.commutes]
      exact rowRing_scalar (algebraMap F (CK F C i) r) v))

theorem corner_apply (i : I) (x : C i) (v : Fin (cq F C i) → CK F C i) :
    (corner M i x).unop v = v ᵥ* cφ F C i x := rfl

/-- The coordinate isomorphisms intertwine the pullbacks. -/
theorem corner_pull {i j : I} {g : G} (p : ρ.act i g = j) (x : C j) :
    corner M i (M.pull p x) = (centerData M).motion.pull p (corner M j x) := by
  apply row_ext
  intro v
  have h := lift_spec M p (cφ F C j x) v
  rw [matPull_apply] at h
  exact ((lift M p).symm_apply_apply _).symm.trans (congrArg (fun w => (lift M p).symm w) h)

/-- The coordinate isomorphism on units. -/
def cu (i : I) : (C i)ˣ →* ((centerData M).CornerRing i)ˣ :=
  Units.map (corner M i).toRingEquiv.toMonoidHom

theorem cu_val (i : I) (a : (C i)ˣ) : (cu M i a).val = corner M i a.val := rfl

theorem cu_send {i j : I} {g : G} (p : ρ.act i g = j) (b : (C j)ˣ) :
    cu M i (M.send p b) = (centerData M).motion.send p (cu M j b) :=
  Units.ext (corner_pull M p b.val)

/-- The central unit comparing the transported twist with the twist of the model. -/
def zeta {i j k : I} {g h : G} (p : ρ.act i g = j) (q : ρ.act j h = k) :
    ((centerData M).CornerRing i)ˣ :=
  (cu M i (M.twist p q))⁻¹ * (centerData M).motion.twist p q

theorem zeta_central {i j k : I} {g h : G} (p : ρ.act i g = j) (q : ρ.act j h = k)
    (y : (centerData M).CornerRing i) : y * (zeta M p q).val = (zeta M p q).val * y := by
  obtain ⟨y, rfl⟩ := ((centerData M).motion.pull (chain p q)).surjective y
  obtain ⟨x, rfl⟩ := (corner M k).surjective y
  have h1 := (centerData M).motion.pull_comp p q (corner M k x)
  have h2 := congrArg (corner M i) (M.pull_comp p q x)
  rw [map_mul, map_mul, corner_pull, corner_pull, corner_pull] at h2
  exact central_of_conj _ (cu M i (M.twist p q)) h1 h2

theorem twist_eq {i j k : I} {g h : G} (p : ρ.act i g = j) (q : ρ.act j h = k) :
    (centerData M).motion.twist p q = cu M i (M.twist p q) * zeta M p q := by
  rw [zeta, mul_inv_cancel_left]

theorem mul_eq {i j k : I} {g h : G} (p : ρ.act i g = j) (q : ρ.act j h = k)
    (a : (C i)ˣ) (b : (C j)ˣ) :
    (centerData M).motion.mul p q (cu M i a) (cu M j b) =
      cu M i (M.mul p q a b) * zeta M p q := by
  change cu M i a * (centerData M).motion.send p (cu M j b) * (centerData M).motion.twist p q =
    cu M i (a * M.send p b * M.twist p q) * zeta M p q
  rw [twist_eq, ← mul_assoc, map_mul, map_mul, cu_send]

/-- The central unit comparing the identity unit of the model with the transported one. -/
def eta (i : I) : ((centerData M).CornerRing i)ˣ :=
  (centerData M).motion.unit i * (cu M i (M.unit i))⁻¹

theorem unit_eq (i : I) : (centerData M).motion.unit i = eta M i * cu M i (M.unit i) := by
  rw [eta, inv_mul_cancel_right]

theorem send_eta {i j : I} {g : G} (p : ρ.act i g = j) :
    (centerData M).motion.send p (eta M j) *
        (centerData M).motion.twist p ((centerData M).ρ.act_one j) =
      cu M i (M.twist p (ρ.act_one j)) := by
  have hB : (centerData M).motion.send p ((centerData M).motion.unit j) *
      (centerData M).motion.twist p ((centerData M).ρ.act_one j) = 1 := by
    have h : (1 : ((centerData M).CornerRing i)ˣ) *
        (centerData M).motion.send p ((centerData M).motion.unit j) *
          (centerData M).motion.twist p ((centerData M).ρ.act_one j) = 1 :=
      (centerData M).motion.mul_unit p 1
    rwa [one_mul] at h
  have hM : (centerData M).motion.send p (cu M j (M.unit j)) *
      cu M i (M.twist p (ρ.act_one j)) = 1 := by
    have h : (1 : (C i)ˣ) * M.send p (M.unit j) * M.twist p (ρ.act_one j) = 1 :=
      M.mul_unit p 1
    rw [one_mul] at h
    rw [← cu_send, ← map_mul, h, map_one]
  have hc : cu M i (M.twist p (ρ.act_one j)) * zeta M p (ρ.act_one j) =
      zeta M p (ρ.act_one j) * cu M i (M.twist p (ρ.act_one j)) :=
    Units.ext (zeta_central M p (ρ.act_one j) _)
  rw [eta, map_mul, map_inv, eq_inv_of_mul_eq_one_left hB, eq_inv_of_mul_eq_one_left hM,
    inv_inv]
  change ((centerData M).motion.twist p (ρ.act_one j))⁻¹ * cu M i (M.twist p (ρ.act_one j)) *
    (centerData M).motion.twist p (ρ.act_one j) = _
  rw [twist_eq, _root_.mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel_left, hc,
    inv_mul_cancel_left]

theorem eta_central (i : I) (y : (centerData M).CornerRing i) :
    y * (eta M i).val = (eta M i).val * y := by
  have hB : (centerData M).motion.send (ρ.act_one i) ((centerData M).motion.unit i) *
      (centerData M).motion.twist (ρ.act_one i) (ρ.act_one i) = 1 :=
    (centerData M).motion.identity i
  have hM : (centerData M).motion.send (ρ.act_one i) (cu M i (M.unit i)) *
      cu M i (M.twist (ρ.act_one i) (ρ.act_one i)) = 1 := by
    rw [← cu_send, ← map_mul]
    exact (congrArg (cu M i) (M.identity i)).trans (map_one _)
  have hs : (centerData M).motion.send (ρ.act_one i) (eta M i) =
      (zeta M (ρ.act_one i) (ρ.act_one i))⁻¹ := by
    rw [eta, map_mul, map_inv, eq_inv_of_mul_eq_one_left hB, eq_inv_of_mul_eq_one_left hM,
      inv_inv, zeta, _root_.mul_inv_rev, inv_inv]
  apply ((centerData M).motion.pull (ρ.act_one i)).injective
  rw [map_mul, map_mul]
  have hv : (centerData M).motion.pull (ρ.act_one i) (eta M i).val =
      ((zeta M (ρ.act_one i) (ρ.act_one i))⁻¹).val := congrArg Units.val hs
  rw [hv]
  exact inv_central _ (zeta_central M (ρ.act_one i) (ρ.act_one i)) _

end Model

section LeafTransfer

variable {F G I Z : Type} [Field F] [Finite F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] [∀ i, Finite (C i)]
    [∀ i, IsSimpleRing (C i)] (M : Motion F ρ C) {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c)

/-- The transported leaf kernel. -/
def leafK (z : Z) : Subalgebra F ((centerData M).CornerRing (c z)) :=
  (D.K z).map (corner M (c z)).toAlgHom

theorem mem_leafK {z : Z} {x : C (c z)} : corner M (c z) x ∈ leafK M D z ↔ x ∈ D.K z := by
  constructor
  · rintro ⟨x', hx', e⟩
    exact (corner M (c z)).injective e ▸ hx'
  · exact fun h => ⟨x, h, rfl⟩

variable (hlin : ∀ z, Subalgebra.center F (C (c z)) ≤ D.K z)

include hlin in
theorem central_mem_leafK {z : Z} {y : (centerData M).CornerRing (c z)}
    (hy : ∀ w, w * y = y * w) : y ∈ leafK M D z := by
  obtain ⟨x, rfl⟩ := (corner M (c z)).surjective y
  refine (mem_leafK M D).mpr (hlin z (Subalgebra.mem_center_iff.mpr fun w =>
    (corner M (c z)).injective ?_))
  rw [map_mul, map_mul]
  exact hy _

include hlin in
theorem leaf_identity (z : Z) :
    ((centerData M).motion.unit (c z) * (cu M (c z) (D.U z 1))⁻¹).val ∈ leafK M D z := by
  have e : (centerData M).motion.unit (c z) * (cu M (c z) (D.U z 1))⁻¹ =
      eta M (c z) * cu M (c z) (M.unit (c z) * (D.U z 1)⁻¹) := by
    rw [unit_eq, map_mul, map_inv, mul_assoc]
  rw [e, Units.val_mul]
  exact (leafK M D z).mul_mem (central_mem_leafK M D hlin (eta_central M _))
    ((mem_leafK M D).mpr (D.identity z))

include hlin in
theorem leaf_product (z : Z) (g h : G) :
    ((centerData M).motion.mul (D.step z g) (D.step (σ.act z g) h) (cu M (c z) (D.U z g))
      (cu M (c (σ.act z g)) (D.U (σ.act z g) h)) *
        (cu M (c z) (D.U z (g * h)))⁻¹).val ∈ leafK M D z := by
  have hc : zeta M (D.step z g) (D.step (σ.act z g) h) * (cu M (c z) (D.U z (g * h)))⁻¹ =
      (cu M (c z) (D.U z (g * h)))⁻¹ * zeta M (D.step z g) (D.step (σ.act z g) h) :=
    Units.ext (zeta_central M _ _ _).symm
  rw [mul_eq, mul_assoc, hc, ← mul_assoc, ← map_inv, ← map_mul, Units.val_mul]
  exact (leafK M D z).mul_mem ((mem_leafK M D).mpr (D.product z g h))
    (central_mem_leafK M D hlin (zeta_central M _ _))

theorem leaf_normal (z : Z) (g : G) (x : (centerData M).CornerRing (c (σ.act z g))) :
    x ∈ leafK M D (σ.act z g) ↔
      (cu M (c z) (D.U z g)).val * (centerData M).motion.pull (D.step z g) x *
        ((cu M (c z) (D.U z g))⁻¹).val ∈ leafK M D z := by
  obtain ⟨x, rfl⟩ := (corner M (c (σ.act z g))).surjective x
  have e : corner M (c z) ((D.U z g).val * M.pull (D.step z g) x * ((D.U z g)⁻¹).val) =
      (cu M (c z) (D.U z g)).val * (centerData M).motion.pull (D.step z g)
        (corner M (c (σ.act z g)) x) * ((cu M (c z) (D.U z g))⁻¹).val := by
    rw [map_mul, map_mul, corner_pull]
    rfl
  rw [mem_leafK, D.normal z g x, ← mem_leafK M D, e]

/-- The leaf family transported to the center spaces. The identity witnesses are corrected
by the central units `eta`, so that target cosets are transported exactly. -/
def leaves : Leaves (centerData M).motion σ c where
  equivariance := D.equivariance
  K := leafK M D
  proper z h := D.proper z (eq_top_iff.mpr fun _ _ =>
    (mem_leafK M D).mp (h ▸ Algebra.mem_top))
  U z g := cu M (c z) (D.U z g)
  V z := cu M (c z) (D.V z) * eta M (c z)
  identity := leaf_identity M D hlin
  product := leaf_product M D hlin
  normal := leaf_normal M D

theorem map_mem_S {z : Z} {g : G} {a : (C (c z))ˣ} (ha : a ∈ D.S z g) :
    cu M (c z) a ∈ (leaves M D hlin).S z g := by
  change (cu M (c z) a * (cu M (c z) (D.U z g))⁻¹).val ∈ leafK M D z
  rw [← map_inv, ← map_mul]
  exact (mem_leafK M D).mpr ha

theorem map_mem_T {z : Z} {g : G} {a : (C (c z))ˣ} (ha : a ∈ D.T z g) :
    cu M (c z) a ∈ (leaves M D hlin).T z g := by
  obtain ⟨a₀, h₀, rfl⟩ := ha
  refine ⟨cu M (c z) a₀, map_mem_S M D hlin h₀, ?_⟩
  change cu M (c z) a₀ * (centerData M).motion.send (D.step z g)
      (cu M (c (σ.act z g)) (D.V (σ.act z g)) * eta M (c (σ.act z g))) *
        (centerData M).motion.twist (D.step z g) ((centerData M).ρ.act_one _) =
    cu M (c z) (a₀ * M.send (D.step z g) (D.V (σ.act z g)) *
      M.twist (D.step z g) (ρ.act_one _))
  rw [map_mul ((centerData M).motion.send (D.step z g)), mul_assoc, mul_assoc, send_eta,
    ← cu_send, ← mul_assoc, ← map_mul, ← map_mul]

/-- The transported family as a linear leaf system. -/
def linearLeaves (htrans : ∀ z w, ∃ g, σ.act z g = w) : LinearLeaves (centerData M) σ c where
  leaves := leaves M D hlin
  sub z :=
    { (leafK M D z).toSubsemiring with
      algebraMap_mem' := fun r => central_mem_leafK M D hlin fun w =>
        (Algebra.commutes r w).symm }
  sub_eq _ _ := Iff.rfl
  trans := htrans

theorem linearLeaves_leaves (htrans : ∀ z w, ∃ g, σ.act z g = w) :
    (linearLeaves M D hlin htrans).leaves = leaves M D hlin := rfl

end LeafTransfer

section Dimension

variable {F G I : Type} [Field F] [Finite F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] [∀ i, Finite (C i)]
    [∀ i, IsSimpleRing (C i)] (M : Motion F ρ C)

/-- The dimension of a simple algebra in terms of its center space. -/
theorem finrank_corner (i : I) :
    finrank F (C i) =
      finrank ((centerData M).K i) ((centerData M).P i) ^ 2 * finrank F ((centerData M).K i) := by
  have h1 : finrank F (C i) =
      finrank F (Matrix (Fin (cq F C i)) (Fin (cq F C i)) (CK F C i)) :=
    (cφ F C i).toLinearEquiv.finrank_eq
  have h2 : finrank (CK F C i) (Fin (cq F C i) → CK F C i) = cq F C i :=
    Module.finrank_fin_fun _
  change _ = finrank (CK F C i) (Fin (cq F C i) → CK F C i) ^ 2 * finrank F (CK F C i)
  rw [h1, h2, Module.finrank_matrix, Fintype.card_fin, sq]

end Dimension

end GI.Auxiliary.SingleExponential.Components.Synchronization.Bridge
