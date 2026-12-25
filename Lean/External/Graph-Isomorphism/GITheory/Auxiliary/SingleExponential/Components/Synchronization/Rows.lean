module

public import GITheory.Auxiliary.SingleExponential.Components.Demand
public import GITheory.Group.Cover

@[expose] public section

/-!
# Simultaneous leaf rows above a shared center

An equivariant level indexes nonempty collections of leaves lying over
shared centers, keeping distinct node indices even when two nodes hold
the same underlying subset of leaves. Intersecting the translated leaf
algebras inside each center corner retains singular rows directly and
produces a native `Leaves` family whenever all generators and the
identity target succeed.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open Ideals Aggregate

variable {F G I Z : Type*} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]

section Cast

def eqAlg {i j : I} (e : i = j) : C i ≃ₐ[F] C j := by
  subst e
  exact AlgEquiv.refl

def eqUnit {i j : I} (e : i = j) : (C i)ˣ ≃* (C j)ˣ :=
  Units.mapEquiv (eqAlg (F := F) e).toMulEquiv

@[simp] theorem eqAlg_rfl (i : I) : eqAlg (F := F) (C := C) (rfl : i = i) = AlgEquiv.refl := rfl

@[simp] theorem eqUnit_rfl (i : I) : eqUnit (F := F) (C := C) (rfl : i = i) = MulEquiv.refl _ := by
  ext x
  rfl

@[simp] theorem eqUnit_val {i j : I} (e : i = j) (u : (C i)ˣ) :
    (eqUnit (F := F) e u).val = eqAlg (F := F) e u.val := by
  subst e
  rfl

@[simp] theorem eqAlg_symm {i j : I} (e : i = j) :
    (eqAlg (F := F) (C := C) e).symm = eqAlg (F := F) e.symm := by
  subst e
  rfl

@[simp] theorem eqUnit_symm {i j : I} (e : i = j) :
    (eqUnit (F := F) (C := C) e).symm = eqUnit (F := F) e.symm := by
  subst e
  rfl

@[simp] theorem eqAlg_symm_apply {i j : I} (e : i = j) (x : C i) :
    eqAlg (F := F) (C := C) e.symm (eqAlg (F := F) (C := C) e x) = x := by
  subst e
  rfl

@[simp] theorem eqAlg_apply_symm {i j : I} (e : i = j) (x : C j) :
    eqAlg (F := F) (C := C) e (eqAlg (F := F) (C := C) e.symm x) = x := by
  subst e
  rfl

@[simp] theorem eqUnit_symm_apply {i j : I} (e : i = j) (u : (C i)ˣ) :
    eqUnit (F := F) (C := C) e.symm (eqUnit (F := F) (C := C) e u) = u := by
  subst e
  rfl

@[simp] theorem eqUnit_apply_symm {i j : I} (e : i = j) (u : (C j)ˣ) :
    eqUnit (F := F) (C := C) e (eqUnit (F := F) (C := C) e.symm u) = u := by
  subst e
  rfl

theorem eqUnit_congr {i j : I} (e : i = j) (f : ∀ k, (C k)ˣ) :
    eqUnit (F := F) (C := C) e (f i) = f j := by
  subst e
  rfl

theorem eqUnit_comp {i j k : I} (e₁ : i = j) (e₂ : j = k) (u : (C i)ˣ) :
    eqUnit (F := F) (C := C) e₂ (eqUnit (F := F) (C := C) e₁ u) =
      eqUnit (F := F) (C := C) (e₁.trans e₂) u := by
  subst e₁
  subst e₂
  rfl

theorem eqUnit_unit (M : Motion F ρ C) {i j : I} (e : i = j) :
    eqUnit (F := F) e (M.unit i) = M.unit j := by
  subst e
  rfl

theorem eqAlg_pull (M : Motion F ρ C) {i i' j j' : I} {g : G}
    (ei : i = i') (ej : j = j') (p : ρ.act i g = j) (x : C j) :
    eqAlg (F := F) ei (M.pull p x) =
      M.pull (show ρ.act i' g = j' by rw [← ei, ← ej, p]) (eqAlg (F := F) ej x) := by
  subst ei
  subst ej
  rfl

theorem eqUnit_mul (M : Motion F ρ C) {i i' j j' k k' : I} {g h : G}
    (ei : i = i') (ej : j = j') (ek : k = k')
    (p : ρ.act i g = j) (q : ρ.act j h = k) (a : (C i)ˣ) (b : (C j)ˣ) :
    eqUnit (F := F) ei (M.mul p q a b) =
      M.mul (show ρ.act i' g = j' by rw [← ei, ← ej, p])
            (show ρ.act j' h = k' by rw [← ej, ← ek, q])
            (eqUnit (F := F) ei a) (eqUnit (F := F) ej b) := by
  subst ei
  subst ej
  subst ek
  rfl

end Cast

section Subset

variable {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) {i : I} (S : Set Z) (hc : ∀ z ∈ S, c z = i)

def localAlg (z : Z) (hz : z ∈ S) : Subalgebra F (C i) :=
  (D.K z).map (eqAlg (F := F) (C := C) (hc z hz)).toAlgHom

theorem mem_localAlg {z : Z} (hz : z ∈ S) (a : C i) :
    a ∈ localAlg D S hc z hz ↔ eqAlg (F := F) (C := C) (hc z hz).symm a ∈ D.K z := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    change eqAlg (F := F) (C := C) (hc z hz).symm (eqAlg (F := F) (C := C) (hc z hz) b) ∈ D.K z
    rwa [eqAlg_symm_apply]
  · intro h
    refine ⟨eqAlg (F := F) (C := C) (hc z hz).symm a, h, ?_⟩
    exact eqAlg_apply_symm (F := F) (C := C) (hc z hz) a

def joint : Subalgebra F (C i) :=
  ⨅ z : Z, ⨅ hz : z ∈ S, localAlg D S hc z hz

theorem mem_joint (a : C i) :
    a ∈ joint D S hc ↔ ∀ z (hz : z ∈ S), eqAlg (F := F) (C := C) (hc z hz).symm a ∈ D.K z := by
  simp only [joint, Algebra.mem_iInf, mem_localAlg]

theorem joint_proper (hne : S.Nonempty) : joint D S hc ≠ ⊤ := by
  obtain ⟨z, hz⟩ := hne
  intro h
  apply D.proper z
  apply top_unique
  intro b _
  have hb : eqAlg (F := F) (C := C) (hc z hz) b ∈ joint D S hc := h.ge Algebra.mem_top
  have := (mem_joint D S hc _).mp hb z hz
  rwa [eqAlg_symm_apply] at this

abbrev Values (S : Set Z) := ∀ z, z ∈ S → (C (c z))ˣ

def row (v : Values (C := C) (c := c) S) (z : Z) (hz : z ∈ S) : C i →ₗ[F] C i :=
  LinearMap.mulRight F ((eqUnit (F := F) (C := C) (hc z hz) (v z hz))⁻¹).val

def space (v : Values (C := C) (c := c) S) : Submodule F (C i) :=
  ⨅ z : Z, ⨅ hz : z ∈ S, (localAlg D S hc z hz).toSubmodule.comap (row S hc v z hz)

theorem mem_space (v : Values (C := C) (c := c) S) (a : C i) :
    a ∈ space D S hc v ↔
      ∀ z (hz : z ∈ S), eqAlg (F := F) (C := C) (hc z hz).symm a * ((v z hz)⁻¹).val ∈ D.K z := by
  simp only [space, Submodule.mem_iInf, Submodule.mem_comap, Subalgebra.mem_toSubmodule,
    row, LinearMap.mulRight_apply, mem_localAlg]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  have he : eqAlg (F := F) (C := C) (hc z hz).symm
      ((eqUnit (F := F) (C := C) (hc z hz) (v z hz))⁻¹).val = ((v z hz)⁻¹).val := by
    rw [← eqUnit_val, map_inv, eqUnit_symm_apply]
  rw [map_mul, he]

theorem space_one :
    space D S hc (fun _ _ => 1) = (joint D S hc).toSubmodule := by
  ext a
  change a ∈ space D S hc _ ↔ a ∈ joint D S hc
  simp only [mem_space, mem_joint, inv_one, Units.val_one, mul_one]

def Source (g : G) (u : (C i)ˣ) : Prop :=
  ∀ z (hz : z ∈ S), eqUnit (F := F) (hc z hz).symm u ∈ D.S z g

def Target (g : G) (u : (C i)ˣ) : Prop :=
  ∀ z (hz : z ∈ S), eqUnit (F := F) (hc z hz).symm u ∈ D.T z g

theorem source_iff (g : G) (u : (C i)ˣ) :
    Source D S hc g u ↔ u.val ∈ space D S hc (fun z _ => D.U z g) := by
  rw [Source, mem_space]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  change ((eqUnit (F := F) (hc z hz).symm u) * (D.U z g)⁻¹).val ∈ D.K z ↔ _
  rw [Units.val_mul, eqUnit_val]

theorem source_one : Source D S hc 1 (M.unit i) := by
  intro z hz
  rw [eqUnit_unit M (hc z hz).symm]
  exact D.one z

theorem source_of_ratio {g : G} {u u' : (C i)ˣ}
    (hu' : Source D S hc g u') (hr : (u * u'⁻¹).val ∈ joint D S hc) :
    Source D S hc g u := by
  intro z hz
  apply D.of_ratio (hu' z hz)
  have h := (mem_joint D S hc _).mp hr z hz
  rw [← eqUnit_val, map_mul, map_inv] at h
  exact h

section FiniteCorner

variable [∀ j, Finite (C j)]

theorem translate {v : Values (C := C) (c := c) S} {u : (C i)ˣ}
    (hu : u.val ∈ space D S hc v) (a : C i) :
    a ∈ joint D S hc ↔ a * u.val ∈ space D S hc v := by
  rw [mem_joint, mem_space]
  have e := (mem_space D S hc v _).mp hu
  constructor
  · intro h z hz
    rw [map_mul, mul_assoc]
    exact (D.K z).mul_mem (h z hz) (e z hz)
  · intro h z hz
    let w := eqUnit (F := F) (hc z hz).symm u * (v z hz)⁻¹
    have hw : w.val ∈ D.K z := by
      simpa only [w, Units.val_mul, eqUnit_val] using e z hz
    have ha : eqAlg (F := F) (hc z hz).symm a * w.val ∈ D.K z := by
      have he := h z hz
      rw [map_mul, mul_assoc] at he
      simpa only [w, Units.val_mul, eqUnit_val] using he
    have r := (D.K z).mul_mem ha (Projection.inverse_mem (D.K z) hw)
    rwa [mul_assoc, Units.mul_inv, mul_one] at r

theorem source_ratio {g : G} {u u' : (C i)ˣ}
    (hu : Source D S hc g u) (hu' : Source D S hc g u') :
    (u * u'⁻¹).val ∈ joint D S hc := by
  rw [mem_joint]
  intro z hz
  rw [← eqUnit_val, map_mul, map_inv]
  exact D.ratio (hu z hz) (hu' z hz)

theorem target_iff_single (z : Z) (g : G) {b : (C (c z))ˣ} (hb : b ∈ D.T z g)
    (a : (C (c z))ˣ) : a ∈ D.T z g ↔ (a * b⁻¹).val ∈ D.K z := by
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  constructor
  · rintro ⟨a₀, ha₀, rfl⟩
    have h := D.ratio ha₀ hb₀
    have e := M.ratio (D.step z g) (ρ.act_one _) a₀ b₀ (D.V (σ.act z g)) (D.V (σ.act z g))
    rw [mul_inv_cancel, map_one, mul_one, mul_inv_cancel, mul_one] at e
    change (M.mul (D.step z g) (ρ.act_one _) a₀ (D.V (σ.act z g)) *
      (M.mul (D.step z g) (ρ.act_one _) b₀ (D.V (σ.act z g)))⁻¹).val ∈ D.K z
    rw [e]
    exact h
  · intro h
    let b' := M.mul (D.step z g) (ρ.act_one _) b₀ (D.V (σ.act z g))
    refine ⟨(a * b'⁻¹) * b₀, ?_, ?_⟩
    · apply D.of_ratio hb₀
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using h
    · change ((a * b'⁻¹) * b₀) * M.send (D.step z g) (D.V (σ.act z g)) *
        M.twist (D.step z g) (ρ.act_one _) = a
      have e : ((a * b'⁻¹) * b₀) * M.send (D.step z g) (D.V (σ.act z g)) *
          M.twist (D.step z g) (ρ.act_one _) = (a * b'⁻¹) * b' := by
        simp only [b', Motion.mul, mul_assoc]
      rw [e, inv_mul_cancel_right]

theorem target_one_iff (u : (C i)ˣ) :
    Target D S hc 1 u ↔ u.val ∈ space D S hc (fun z _ => D.V z) := by
  rw [Target, mem_space]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  rw [target_iff_single D z 1 (D.target z), Units.val_mul, eqUnit_val]

theorem target_ratio {g : G} {u u' : (C i)ˣ}
    (hu : Target D S hc g u) (hu' : Target D S hc g u') :
    (u * u'⁻¹).val ∈ joint D S hc := by
  rw [mem_joint]
  intro z hz
  rw [← eqUnit_val, map_mul, map_inv]
  exact (target_iff_single D z g (hu' z hz) _).mp (hu z hz)

theorem target_of_ratio {g : G} {u u' : (C i)ˣ}
    (hu' : Target D S hc g u') (hr : (u * u'⁻¹).val ∈ joint D S hc) :
    Target D S hc g u := by
  intro z hz
  apply (target_iff_single D z g (hu' z hz) _).mpr
  have h := (mem_joint D S hc _).mp hr z hz
  rw [← eqUnit_val, map_mul, map_inv] at h
  exact h

end FiniteCorner

end Subset

section LevelSec

variable {Y : Type*} {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    {τ : RightAction G Y} {center : Y → I}

/-- An equivariant level of nonempty leaf collections above shared centers.
Distinct node indices `y : Y` may carry identical subsets `mem y`. -/
structure Level (M : Motion F ρ C) (σ : RightAction G Z) (c : Z → I)
    (τ : RightAction G Y) (center : Y → I) where
  equiv : ∀ y g, center (τ.act y g) = ρ.act (center y) g
  mem : Y → Set Z
  nonempty : ∀ y, (mem y).Nonempty
  fiber : ∀ y z, z ∈ mem y → c z = center y
  act_mem : ∀ y g z, z ∈ mem y → σ.act z g ∈ mem (τ.act y g)

namespace Level

variable (L : Level M σ c τ center) (D : Leaves M σ c)

include L in
theorem step (y : Y) (g : G) : ρ.act (center y) g = center (τ.act y g) :=
  (L.equiv y g).symm

theorem act_mem_iff (y : Y) (g : G) (z : Z) :
    σ.act z g ∈ L.mem (τ.act y g) ↔ z ∈ L.mem y := by
  constructor
  · intro h
    have h' := L.act_mem (τ.act y g) g⁻¹ (σ.act z g) h
    simpa only [← σ.act_mul, ← τ.act_mul, mul_inv_cancel, σ.act_one, τ.act_one] using h'
  · exact L.act_mem y g z

abbrev nodeAlg (y : Y) : Subalgebra F (C (center y)) :=
  joint D (L.mem y) (L.fiber y)

abbrev nodeSource (y : Y) (g : G) (u : (C (center y))ˣ) : Prop :=
  Source D (L.mem y) (L.fiber y) g u

abbrev nodeTarget (y : Y) (g : G) (u : (C (center y))ˣ) : Prop :=
  Target D (L.mem y) (L.fiber y) g u

theorem nodeAlg_proper (y : Y) : L.nodeAlg D y ≠ ⊤ :=
  joint_proper D (L.mem y) (L.fiber y) (L.nonempty y)

theorem nodeSource_one (y : Y) : L.nodeSource D y 1 (M.unit (center y)) :=
  source_one D (L.mem y) (L.fiber y)

theorem nodeSource_mul {y : Y} {g h : G} {u : (C (center y))ˣ}
    {v : (C (center (τ.act y g)))ˣ}
    (hu : L.nodeSource D y g u) (hv : L.nodeSource D (τ.act y g) h v) :
    L.nodeSource D y (g * h) (M.mul (L.step y g) (L.step (τ.act y g) h) u v) := by
  intro z hz
  have hz' : σ.act z g ∈ L.mem (τ.act y g) := L.act_mem y g z hz
  have hz'' : σ.act (σ.act z g) h ∈ L.mem (τ.act (τ.act y g) h) := L.act_mem (τ.act y g) h _ hz'
  have e := eqUnit_mul (F := F) M (L.fiber y z hz).symm (L.fiber (τ.act y g) _ hz').symm
    (L.fiber (τ.act (τ.act y g) h) _ hz'').symm (L.step y g) (L.step (τ.act y g) h) u v
  rw [e]
  exact D.mul (hu z hz) (hv _ hz')

theorem nodeSource_target {y : Y} {g h : G} {u : (C (center y))ˣ}
    {v : (C (center (τ.act y g)))ˣ}
    (hu : L.nodeSource D y g u) (hv : L.nodeTarget D (τ.act y g) h v) :
    L.nodeTarget D y (g * h) (M.mul (L.step y g) (L.step (τ.act y g) h) u v) := by
  intro z hz
  have hz' : σ.act z g ∈ L.mem (τ.act y g) := L.act_mem y g z hz
  have hz'' : σ.act (σ.act z g) h ∈ L.mem (τ.act (τ.act y g) h) := L.act_mem (τ.act y g) h _ hz'
  have e := eqUnit_mul (F := F) M (L.fiber y z hz).symm (L.fiber (τ.act y g) _ hz').symm
    (L.fiber (τ.act (τ.act y g) h) _ hz'').symm (L.step y g) (L.step (τ.act y g) h) u v
  rw [e]
  exact D.mul_target (hu z hz) (hv _ hz')

section FiniteLevel

variable [∀ j, Finite (C j)]

theorem nodeSource_inv {y : Y} {g : G} {u : (C (center y))ˣ}
    (hu : L.nodeSource D y g u) :
    ∃ v : (C (center (τ.act y g)))ˣ, L.nodeSource D (τ.act y g) g⁻¹ v ∧
      M.mul (L.step y g) (L.step (τ.act y g) g⁻¹) u v = M.unit (center y) := by
  obtain ⟨v, hv⟩ := M.exists_inverse (L.step y g) u
  rw [M.mul_end _ _ (L.step (τ.act y g) g⁻¹)] at hv
  refine ⟨v, ?_, hv⟩
  intro w hw
  have hw0 : σ.act w g⁻¹ ∈ L.mem y := by
    have h := L.act_mem (τ.act y g) g⁻¹ w hw
    simpa only [← τ.act_mul, mul_inv_cancel, τ.act_one] using h
  have hact : σ.act (σ.act w g⁻¹) g = w := by
    rw [← σ.act_mul, inv_mul_cancel, σ.act_one]
  have hu0 : eqUnit (F := F) (L.fiber y (σ.act w g⁻¹) hw0).symm u ∈ D.S (σ.act w g⁻¹) g :=
    hu (σ.act w g⁻¹) hw0
  have hmul : eqUnit (F := F) (L.fiber y (σ.act w g⁻¹) hw0).symm
      (M.mul (L.step y g) (L.step (τ.act y g) g⁻¹) u v) ∈ D.S (σ.act w g⁻¹) (g * g⁻¹) := by
    rw [hv, eqUnit_unit M (L.fiber y (σ.act w g⁻¹) hw0).symm, mul_inv_cancel]
    exact D.one (σ.act w g⁻¹)
  have he : eqUnit (F := F) (L.fiber y (σ.act w g⁻¹) hw0).symm
      (M.mul (L.step y g) (L.step (τ.act y g) g⁻¹) u v) =
      M.mul (D.step (σ.act w g⁻¹) g) (D.step (σ.act (σ.act w g⁻¹) g) g⁻¹)
        (eqUnit (F := F) (L.fiber y (σ.act w g⁻¹) hw0).symm u)
        (eqUnit (F := F) (L.fiber (τ.act y g) (σ.act (σ.act w g⁻¹) g) (hact.symm ▸ hw)).symm v) := by
    have hback : σ.act (σ.act (σ.act w g⁻¹) g) g⁻¹ = σ.act w g⁻¹ := by
      rw [hact]
    exact eqUnit_mul (F := F) M (L.fiber y (σ.act w g⁻¹) hw0).symm
      (L.fiber (τ.act y g) (σ.act (σ.act w g⁻¹) g) (hact.symm ▸ hw)).symm
      (L.fiber (τ.act (τ.act y g) g⁻¹) (σ.act (σ.act (σ.act w g⁻¹) g) g⁻¹)
        (by simpa only [hback, ← τ.act_mul, mul_inv_cancel, τ.act_one] using hw0)).symm
      (L.step y g) (L.step (τ.act y g) g⁻¹) u v
  rw [he] at hmul
  have hres := D.cancel hu0 hmul
  have hcongr : ∀ {z₁ z₂ : Z} (ez : z₁ = z₂) (h₁ : c z₁ = center (τ.act y g))
      (h₂ : c z₂ = center (τ.act y g)),
      eqUnit (F := F) (C := C) h₁.symm v ∈ D.S z₁ g⁻¹ →
      eqUnit (F := F) (C := C) h₂.symm v ∈ D.S z₂ g⁻¹ := by
    rintro _ _ rfl _ _
    exact id
  exact hcongr hact (L.fiber (τ.act y g) _ (hact.symm ▸ hw)) (L.fiber (τ.act y g) w hw) hres

theorem nodeSource_normal {y : Y} {g : G} {u : (C (center y))ˣ}
    (hu : L.nodeSource D y g u) (x : C (center (τ.act y g))) :
    x ∈ L.nodeAlg D (τ.act y g) ↔
      u.val * M.pull (L.step y g) x * (u⁻¹).val ∈ L.nodeAlg D y := by
  rw [mem_joint, mem_joint]
  constructor
  · intro hx z hz
    have hz' : σ.act z g ∈ L.mem (τ.act y g) := L.act_mem y g z hz
    have hxz : eqAlg (F := F) (L.fiber (τ.act y g) _ hz').symm x ∈ D.K (σ.act z g) := hx _ hz'
    have hcon := (D.normal z g _).mp hxz
    have hu' : (eqUnit (F := F) (L.fiber y z hz).symm u * (D.U z g)⁻¹).val ∈ D.K z := hu z hz
    have hconj := (D.K z).mul_mem ((D.K z).mul_mem hu' hcon) (Projection.inverse_mem (D.K z) hu')
    have hsimp : (eqUnit (F := F) (L.fiber y z hz).symm u * (D.U z g)⁻¹).val *
        ((D.U z g).val * M.pull (D.step z g) (eqAlg (F := F) (L.fiber (τ.act y g) _ hz').symm x) *
          ((D.U z g)⁻¹).val) *
        ((eqUnit (F := F) (L.fiber y z hz).symm u * (D.U z g)⁻¹)⁻¹).val =
        eqAlg (F := F) (L.fiber y z hz).symm (u.val * M.pull (L.step y g) x * (u⁻¹).val) := by
      simp only [Units.val_mul, mul_inv_rev, inv_inv, mul_assoc, Units.inv_mul_cancel_left]
      rw [map_mul, map_mul, ← eqUnit_val, ← eqUnit_val, map_inv,
        eqAlg_pull (F := F) M (L.fiber y z hz).symm (L.fiber (τ.act y g) _ hz').symm (L.step y g) x]
    rwa [hsimp] at hconj
  · intro hx w hw
    have hw0 : σ.act w g⁻¹ ∈ L.mem y := by
      have h := L.act_mem (τ.act y g) g⁻¹ w hw
      simpa only [← τ.act_mul, mul_inv_cancel, τ.act_one] using h
    have hact : σ.act (σ.act w g⁻¹) g = w := by
      rw [← σ.act_mul, inv_mul_cancel, σ.act_one]
    have h1 := hx (σ.act w g⁻¹) hw0
    have hu' : (eqUnit (F := F) (L.fiber y (σ.act w g⁻¹) hw0).symm u *
        (D.U (σ.act w g⁻¹) g)⁻¹).val ∈ D.K (σ.act w g⁻¹) := hu (σ.act w g⁻¹) hw0
    have h2 := (D.K (σ.act w g⁻¹)).mul_mem
      ((D.K (σ.act w g⁻¹)).mul_mem (Projection.inverse_mem (D.K (σ.act w g⁻¹)) hu') h1) hu'
    have hz' : σ.act (σ.act w g⁻¹) g ∈ L.mem (τ.act y g) := hact.symm ▸ hw
    have hsimp : ((eqUnit (F := F) (L.fiber y (σ.act w g⁻¹) hw0).symm u *
          (D.U (σ.act w g⁻¹) g)⁻¹)⁻¹).val *
        eqAlg (F := F) (L.fiber y (σ.act w g⁻¹) hw0).symm (u.val * M.pull (L.step y g) x * (u⁻¹).val) *
        (eqUnit (F := F) (L.fiber y (σ.act w g⁻¹) hw0).symm u * (D.U (σ.act w g⁻¹) g)⁻¹).val =
        (D.U (σ.act w g⁻¹) g).val *
          M.pull (D.step (σ.act w g⁻¹) g) (eqAlg (F := F) (L.fiber (τ.act y g) _ hz').symm x) *
          ((D.U (σ.act w g⁻¹) g)⁻¹).val := by
      rw [map_mul, map_mul, ← eqUnit_val, ← eqUnit_val, map_inv,
        eqAlg_pull (F := F) M (L.fiber y (σ.act w g⁻¹) hw0).symm (L.fiber (τ.act y g) _ hz').symm
          (L.step y g) x]
      simp only [Units.val_mul, mul_inv_rev, inv_inv, mul_assoc, Units.inv_mul_cancel_left]
    rw [hsimp] at h2
    have hres := (D.normal (σ.act w g⁻¹) g _).mpr h2
    have hcongr : ∀ {z₁ z₂ : Z} (ez : z₁ = z₂) (h₁ : c z₁ = center (τ.act y g))
        (h₂ : c z₂ = center (τ.act y g)),
        eqAlg (F := F) (C := C) h₁.symm x ∈ D.K z₁ →
        eqAlg (F := F) (C := C) h₂.symm x ∈ D.K z₂ := by
      rintro _ _ rfl _ _
      exact id
    exact hcongr hact (L.fiber (τ.act y g) _ hz') (L.fiber (τ.act y g) w hw) hres

/-- All generators and the identity target succeed on every node of the level. -/
structure Successful (gens : List G) : Prop where
  source : ∀ y, ∀ g ∈ gens, ∃ u, L.nodeSource D y g u
  target : ∀ y, ∃ v, L.nodeTarget D y 1 v

theorem Successful.all_source {gens : List G} (hgen : listGroup gens = ⊤)
    (hs : L.Successful D gens) (g : G) : ∀ y, ∃ u, L.nodeSource D y g u := by
  have hg : g ∈ listGroup gens := by rw [hgen]; exact Subgroup.mem_top g
  refine Subgroup.closure_induction (p := fun g _ => ∀ y, ∃ u, L.nodeSource D y g u)
    ?_ ?_ ?_ ?_ hg
  · intro a ha y
    exact hs.source y a ha
  · intro y
    exact ⟨M.unit (center y), L.nodeSource_one D y⟩
  · intro a b _ _ ha hb y
    obtain ⟨u, hu⟩ := ha y
    obtain ⟨v, hv⟩ := hb (τ.act y a)
    exact ⟨M.mul (L.step y a) (L.step (τ.act y a) b) u v, L.nodeSource_mul D hu hv⟩
  · intro a _ ha y
    obtain ⟨u, hu⟩ := ha (τ.act y a⁻¹)
    obtain ⟨v, hv, _⟩ := L.nodeSource_inv D hu
    have hy : τ.act (τ.act y a⁻¹) a = y := by
      rw [← τ.act_mul, inv_mul_cancel, τ.act_one]
    exact ⟨eqUnit (F := F) (congrArg center hy) v, by
      intro z hz
      have hz' : z ∈ L.mem (τ.act (τ.act y a⁻¹) a) := hy.symm ▸ hz
      rw [eqUnit_comp]
      exact hv z hz'⟩

def Successful.toLeaves {gens : List G} (hgen : listGroup gens = ⊤)
    (hs : L.Successful D gens) : Leaves M τ center where
  equivariance := L.equiv
  K := L.nodeAlg D
  proper := L.nodeAlg_proper D
  U := fun y g => Classical.choose (hs.all_source L D hgen g y)
  V := fun y => Classical.choose (hs.target y)
  identity := fun y =>
    source_ratio D (L.mem y) (L.fiber y) (L.nodeSource_one D y)
      (Classical.choose_spec (hs.all_source L D hgen 1 y))
  product := fun y g h =>
    source_ratio D (L.mem y) (L.fiber y)
      (L.nodeSource_mul D (Classical.choose_spec (hs.all_source L D hgen g y))
        (Classical.choose_spec (hs.all_source L D hgen h (τ.act y g))))
      (Classical.choose_spec (hs.all_source L D hgen (g * h) y))
  normal := fun y g x =>
    L.nodeSource_normal D (Classical.choose_spec (hs.all_source L D hgen g y)) x

theorem Successful.toLeaves_S {gens : List G} (hgen : listGroup gens = ⊤)
    (hs : L.Successful D gens) (y : Y) (g : G) (u : (C (center y))ˣ) :
    u ∈ (hs.toLeaves L D hgen).S y g ↔ L.nodeSource D y g u := by
  have hU := Classical.choose_spec (hs.all_source L D hgen g y)
  constructor
  · exact fun hr => source_of_ratio D (L.mem y) (L.fiber y) hU hr
  · exact fun hu => source_ratio D (L.mem y) (L.fiber y) hu hU

theorem Successful.toLeaves_T {gens : List G} (hgen : listGroup gens = ⊤)
    (hs : L.Successful D gens) (y : Y) (g : G) (u : (C (center y))ˣ) :
    u ∈ (hs.toLeaves L D hgen).T y g ↔ L.nodeTarget D y g u := by
  have hU := Classical.choose_spec (hs.all_source L D hgen g y)
  have hV := Classical.choose_spec (hs.target (τ.act y g))
  have hUV : L.nodeTarget D y g
      (M.mul (L.step y g) (ρ.act_one _) (Classical.choose (hs.all_source L D hgen g y))
        (Classical.choose (hs.target (τ.act y g)))) := by
    have h1 := L.nodeSource_target D hU hV
    rw [mul_one, M.mul_end _ _ (ρ.act_one _)] at h1
    exact h1
  have hmem : M.mul (L.step y g) (ρ.act_one _)
      (Classical.choose (hs.all_source L D hgen g y))
      (Classical.choose (hs.target (τ.act y g))) ∈ (hs.toLeaves L D hgen).T y g :=
    ⟨_, (hs.toLeaves L D hgen).base y g, rfl⟩
  rw [target_iff_single (hs.toLeaves L D hgen) y g hmem]
  constructor
  · exact fun hr => target_of_ratio D (L.mem y) (L.fiber y) hUV hr
  · exact fun hu => target_ratio D (L.mem y) (L.fiber y) hu hUV

end FiniteLevel

end Level

end LevelSec

section DemandLift

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand}

/-- A successful transitive level over an existing `Demand` lifts directly
to a new `Demand` on the level indices without arrow conversion. -/
def liftDemand {m : ℕ} (pos : 0 < m) (τ : RightAction G (Fin m))
    (trans : ∀ i j, ∃ g, τ.act i g = j)
    (center : Fin m → (vertex P R d).Center)
    (A : Demand P R x y d)
    (L : Level (vertex P R d).motion A.action A.c τ center)
    {gens : List G} (hgen : listGroup gens = ⊤)
    (hs : L.Successful A.rules gens) : Demand P R x y d where
  n := m
  pos := pos
  action := τ
  trans := trans
  c := center
  rules := hs.toLeaves L A.rules hgen
  source := fun h i => by
    rw [hs.toLeaves_S L A.rules hgen]
    intro z hz
    rw [eqUnit_congr (F := F) (L.fiber i z hz).symm (fun k => (vertex P R d).correction k (allowed d h))]
    exact A.source h z
  target := fun h i => by
    rw [hs.toLeaves_T L A.rules hgen]
    intro z hz
    rw [eqUnit_congr (F := F) (L.fiber i z hz).symm (fun k => (vertex P R d).correction k (allowed d h))]
    exact A.target h z

end DemandLift

end GI.Auxiliary.SingleExponential.Components.Synchronization
