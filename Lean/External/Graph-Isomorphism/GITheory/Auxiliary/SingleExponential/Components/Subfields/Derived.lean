module

public import GITheory.Auxiliary.SingleExponential.Components.Subfields.Pairs
public import GITheory.Auxiliary.SingleExponential.Operators.Simple
public import GITheory.Auxiliary.SingleExponential.Rectangle.Inner

@[expose] public section

/-!
# Common centralizing lifts on the second derived subgroup of a pair stabilizer

When every leaf kernel has full center closure in its finite simple corner,
each kernel is itself a finite simple algebra. On the stabilizer `H` of a
same-center ordered pair of leaves, the twisted fiber group acts on the
common corner by algebra automorphisms. On the first derived subgroup `H'`,
commutator-innerness on each simple kernel and commutativity of automorphisms
of the finite center field produce separate centralizing lifts for the two
leaves. Since two centralizing lifts of the same group element differ by a
central unit of the corner, and central units lie in the center of the
kernel of the corner action, passing to the second derived subgroup `H''`
yields a common centralizing lift for both leaves. Membership in every cell
of the pair comparison table is therefore constant on right cosets of `H''`,
and two applications of `Operators.Escape.derived_index` bound `[H : H'']`
by `2 ^ (4 * s)`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Subfields

open GI.FiniteAlgebra GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Rectangle Ideals Aggregate
open scoped commutatorElement

section FiniteFieldAut

theorem finiteField_algEquiv_comm {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]
    (e f : K ≃ₐ[F] K) (x : K) : e (f x) = f (e x) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨z, hz⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have pow_of (g : K ≃ₐ[F] K) : ∃ k : ℕ, g z.val = z.val ^ k := by
    have hne : g z.val ≠ 0 := fun h => z.ne_zero (g.injective (h.trans (map_zero g).symm))
    obtain ⟨k, hk⟩ := hz (Units.mk0 (g z.val) hne)
    refine ⟨k, ?_⟩
    have hval := congrArg Units.val hk
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hval.symm
  obtain ⟨i, hi⟩ := pow_of e
  obtain ⟨j, hj⟩ := pow_of f
  obtain ⟨m, hm⟩ := hz (Units.mk0 x hx)
  have hxpow : x = z.val ^ m := by
    have hval := congrArg Units.val hm
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hval.symm
  rw [hxpow, map_pow, map_pow, map_pow, map_pow, hj, hi, map_pow, map_pow, hi, hj,
    pow_right_comm _ i j]

theorem finiteField_algEquiv_commutator {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]
    (e f : K ≃ₐ[F] K) (x : K) : (e * f * e⁻¹ * f⁻¹) x = x := by
  change e (f (e.symm (f.symm x))) = x
  rw [finiteField_algEquiv_comm e f (e.symm (f.symm x)),
    finiteField_algEquiv_comm e e.symm (f.symm x)]
  simp

end FiniteFieldAut

section StabilizedLeaf

variable {F G I Z : Type*} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c)

theorem mem_S_mul_of_fix {z : Z} {g h : G} (ez : σ.act z g = z)
    (q2 : ρ.act (c z) h = c z) {a b : (C (c z))ˣ}
    (ha : a ∈ D.S z g) (hb : b ∈ D.S z h) :
    M.mul ((D.step z g).trans (congrArg c ez)) q2 a b ∈ D.S z (g * h) := by
  have ht : ∀ (w : Z) (ew : σ.act z g = w) (eq : w = z)
      (p1 : ρ.act (c z) g = c w) (p2 : ρ.act (c w) h = c (σ.act w h))
      (q2' : ρ.act (c z) h = c z) (b' : (C (c z))ˣ),
      (∀ (u : (C (c w))ˣ), u ∈ D.S w h → M.mul p1 p2 a u ∈ D.S z (g * h)) →
      b' ∈ D.S z h → M.mul (p1.trans (congrArg c eq)) q2' a b' ∈ D.S z (g * h) := by
    rintro w _ rfl p1 p2 q2' b' hmul hb'
    rw [M.mul_end p1 q2' p2]
    exact hmul b' hb'
  exact ht (σ.act z g) rfl ez (D.step z g) (D.step (σ.act z g) h) q2 b (fun u hu => D.mul ha hu) hb

variable [∀ i, Finite (C i)]

theorem mem_S_inv_of_fix {z : Z} {g : G} (ez : σ.act z g = z)
    (q2 : ρ.act (c z) g⁻¹ = c z) {a b : (C (c z))ˣ}
    (ha : a ∈ D.S z g)
    (hab : M.mul ((D.step z g).trans (congrArg c ez)) q2 a b = M.unit (c z)) :
    b ∈ D.S z g⁻¹ := by
  have ht : ∀ (w : Z) (ew : σ.act z g = w) (eq : w = z)
      (p1 : ρ.act (c z) g = c w) (p2 : ρ.act (c w) g⁻¹ = c (σ.act w g⁻¹))
      (q2' : ρ.act (c z) g⁻¹ = c z) (b' : (C (c z))ˣ),
      (∀ (u : (C (c w))ˣ), M.mul p1 p2 a u ∈ D.S z (g * g⁻¹) → u ∈ D.S w g⁻¹) →
      M.mul (p1.trans (congrArg c eq)) q2' a b' = M.unit (c z) → b' ∈ D.S z g⁻¹ := by
    rintro w _ rfl p1 p2 q2' b' hcan hmul
    apply hcan b'
    rw [M.mul_end p1 p2 q2', hmul, mul_inv_cancel]
    exact D.one w
  exact ht (σ.act z g) rfl ez (D.step z g) (D.step (σ.act z g) g⁻¹) q2 b
    (fun u hu => D.cancel ha hu) hab

private theorem normal_of_mem_S_fix {z : Z} {g : G} (ez : σ.act z g = z)
    {a : (C (c z))ˣ} (ha : a ∈ D.S z g) (b : C (c z)) :
    b ∈ D.K z ↔ a.val * M.pull ((D.step z g).trans (congrArg c ez)) b * (a⁻¹).val ∈ D.K z := by
  have ht : ∀ (w : Z) (ew : σ.act z g = w) (eq : w = z)
      (p1 : ρ.act (c z) g = c w) (b' : C (c z)),
      (∀ x : C (c w), x ∈ D.K w ↔ a.val * M.pull p1 x * (a⁻¹).val ∈ D.K z) →
      (b' ∈ D.K z ↔ a.val * M.pull (p1.trans (congrArg c eq)) b' * (a⁻¹).val ∈ D.K z) := by
    rintro w _ rfl p1 b' hnorm
    exact hnorm b'
  exact ht (σ.act z g) rfl ez (D.step z g) b (normal_of_mem_S D ha)

end StabilizedLeaf

section PairStabilizer

variable {F G I Z : Type*} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) (p : SameCenter c)

/-- Stabilizer `H` of a same-center ordered pair `p` under the pair action. -/
abbrev pairStab : Subgroup G := (pairAction D).stabilizer p

theorem pairStab_fix_fst (g : pairStab D p) : σ.act p.1.1 g.val = p.1.1 :=
  congrArg (fun q : SameCenter c => q.1.1) g.property

theorem pairStab_fix_snd (g : pairStab D p) : σ.act p.1.2 g.val = p.1.2 :=
  congrArg (fun q : SameCenter c => q.1.2) g.property

theorem pairStab_fix_center (g : pairStab D p) : ρ.act (pairCenter p) g.val = pairCenter p :=
  (D.step p.1.1 g.val).trans (congrArg c (pairStab_fix_fst D p g))

/-- First derived subgroup `H'` inside the pair stabilizer `H`. -/
abbrev firstDerived : Subgroup (pairStab D p) := commutator (pairStab D p)

/-- Second derived subgroup `H''` inside the pair stabilizer `H`. -/
abbrev secondDerived : Subgroup (pairStab D p) :=
  (commutator (firstDerived D p)).map (firstDerived D p).subtype

/-- Elements of the twisted fiber group over the pair stabilizer `H`. -/
@[ext]
structure Fiber where
  g : pairStab D p
  a : (C (pairCenter p))ˣ

namespace Fiber

variable {D p}

def mul (x y : Fiber D p) : Fiber D p :=
  ⟨x.g * y.g, M.mul (pairStab_fix_center D p x.g) (pairStab_fix_center D p y.g) x.a y.a⟩

def one : Fiber D p := ⟨1, M.unit (pairCenter p)⟩

def inv (x : Fiber D p) : Fiber D p :=
  ⟨x.g⁻¹, (M.exists_inverse (pairStab_fix_center D p x.g) x.a).choose⟩

private theorem mul_inv_right (x : Fiber D p) : mul x (inv x) = one := by
  apply Fiber.ext
  · exact mul_inv_cancel x.g
  · change M.mul (pairStab_fix_center D p x.g) (pairStab_fix_center D p x.g⁻¹) x.a
      (M.exists_inverse (pairStab_fix_center D p x.g) x.a).choose = M.unit (pairCenter p)
    have hspec := (M.exists_inverse (pairStab_fix_center D p x.g) x.a).choose_spec
    rwa [M.mul_end (pairStab_fix_center D p x.g) _ (pairStab_fix_center D p x.g⁻¹)] at hspec

theorem mul_assoc' (x y z : Fiber D p) : mul (mul x y) z = mul x (mul y z) := by
  apply Fiber.ext
  · exact _root_.mul_assoc x.g y.g z.g
  · exact M.assoc (pairStab_fix_center D p x.g) (pairStab_fix_center D p y.g)
      (pairStab_fix_center D p z.g) x.a y.a z.a

theorem one_mul' (x : Fiber D p) : mul one x = x := by
  apply Fiber.ext
  · exact _root_.one_mul x.g
  · exact M.unit_mul (pairStab_fix_center D p x.g) x.a

theorem mul_one' (x : Fiber D p) : mul x one = x := by
  apply Fiber.ext
  · exact _root_.mul_one x.g
  · exact M.mul_unit (pairStab_fix_center D p x.g) x.a

theorem inv_mul_left (x : Fiber D p) : mul (inv x) x = one := by
  have h1 : mul x (mul (inv x) x) = mul x one := by
    rw [← mul_assoc', mul_inv_right, one_mul', mul_one']
  apply Fiber.ext
  · exact inv_mul_cancel x.g
  · have ha : M.mul (pairStab_fix_center D p x.g) (pairStab_fix_center D p (x.g⁻¹ * x.g))
        x.a (mul (inv x) x).a =
        M.mul (pairStab_fix_center D p x.g) (pairStab_fix_center D p 1)
          x.a (M.unit (pairCenter p)) := congrArg Fiber.a h1
    have hg1 : x.g⁻¹ * x.g = 1 := inv_mul_cancel x.g
    have ha' : M.mul (pairStab_fix_center D p x.g) (pairStab_fix_center D p 1)
        x.a (mul (inv x) x).a =
        M.mul (pairStab_fix_center D p x.g) (pairStab_fix_center D p 1)
          x.a (M.unit (pairCenter p)) := by
      simpa only [hg1] using ha
    exact M.cancel_left (pairStab_fix_center D p x.g)
      (pairStab_fix_center D p 1) x.a ha'

instance : Group (Fiber D p) where
  mul := mul
  one := one
  inv := inv
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  inv_mul_cancel := inv_mul_left

@[simp] theorem one_g : (1 : Fiber D p).g = 1 := rfl
@[simp] theorem one_a : (1 : Fiber D p).a = M.unit (pairCenter p) := rfl
@[simp] theorem mul_g (x y : Fiber D p) : (x * y).g = x.g * y.g := rfl
@[simp] theorem mul_a (x y : Fiber D p) :
    (x * y).a = M.mul (pairStab_fix_center D p x.g) (pairStab_fix_center D p y.g) x.a y.a := rfl
@[simp] theorem inv_g (x : Fiber D p) : (x⁻¹).g = x.g⁻¹ := rfl

end Fiber

/-- Projection from the twisted fiber group to the pair stabilizer `H`. -/
def fiberFst : Fiber D p →* pairStab D p where
  toFun x := x.g
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Exact group action of the twisted fiber group on the common corner by algebra automorphisms. -/
def fiberAct : Fiber D p →* (C (pairCenter p) ≃ₐ[F] C (pairCenter p)) :=
  MonoidHom.mk' (fun x => (M.pull (pairStab_fix_center D p x.g)).trans (conjAlgEquiv x.a))
    fun x y => by
      ext w
      change (M.mul (pairStab_fix_center D p x.g) (pairStab_fix_center D p y.g) x.a y.a).val *
          M.pull (pairStab_fix_center D p (x.g * y.g)) w *
          ((M.mul (pairStab_fix_center D p x.g) (pairStab_fix_center D p y.g) x.a y.a)⁻¹).val =
        x.a.val *
          M.pull (pairStab_fix_center D p x.g)
            (y.a.val * M.pull (pairStab_fix_center D p y.g) w * (y.a⁻¹).val) *
          (x.a⁻¹).val
      have hpc := M.pull_comp (pairStab_fix_center D p x.g) (pairStab_fix_center D p y.g) w
      set t := M.twist (pairStab_fix_center D p x.g) (pairStab_fix_center D p y.g)
      have hpc' : M.pull (pairStab_fix_center D p x.g)
            (M.pull (pairStab_fix_center D p y.g) w) =
          t.val * M.pull (pairStab_fix_center D p (x.g * y.g)) w * (t⁻¹).val := by
        have hm := congrArg (· * (t⁻¹).val) hpc
        simpa only [mul_assoc, Units.mul_inv, mul_one] using hm
      rw [map_mul, map_mul, hpc']
      change (x.a * M.send (pairStab_fix_center D p x.g) y.a * t).val *
          M.pull (pairStab_fix_center D p (x.g * y.g)) w *
          ((x.a * M.send (pairStab_fix_center D p x.g) y.a * t)⁻¹).val = _
      simp only [mul_inv_rev, Units.val_mul, Motion.send_val, mul_assoc]
      rfl

theorem fiberAct_apply (x : Fiber D p) (w : C (pairCenter p)) :
    fiberAct D p x w = x.a.val * M.pull (pairStab_fix_center D p x.g) w * (x.a⁻¹).val := rfl

/-- Embed a corner unit into the fiber over `1 ∈ H`. -/
def fiberScalar (u : (C (pairCenter p))ˣ) : Fiber D p :=
  ⟨1, u * M.unit (pairCenter p)⟩

theorem fiberScalar_mul (u : (C (pairCenter p))ˣ) (x : Fiber D p) :
    fiberScalar D p u * x = ⟨x.g, u * x.a⟩ := by
  apply Fiber.ext
  · exact one_mul x.g
  · change M.mul (ρ.act_one (pairCenter p)) (pairStab_fix_center D p x.g)
      (u * M.unit (pairCenter p)) x.a = u * x.a
    have hmul : M.mul (ρ.act_one (pairCenter p)) (pairStab_fix_center D p x.g)
        (u * M.unit (pairCenter p)) x.a =
        u * M.mul (ρ.act_one (pairCenter p)) (pairStab_fix_center D p x.g)
          (M.unit (pairCenter p)) x.a := by
      simp only [Motion.mul, mul_assoc]
    rw [hmul, M.unit_mul]

theorem fiberAct_fiberScalar (u : (C (pairCenter p))ˣ) :
    fiberAct D p (fiberScalar D p u) = conjAlgEquiv u := by
  have hone : ∀ w : C (pairCenter p),
      (M.unit (pairCenter p)).val * M.pull (ρ.act_one (pairCenter p)) w *
        ((M.unit (pairCenter p))⁻¹).val = w := fun w =>
    AlgEquiv.congr_fun (fiberAct D p).map_one w
  ext w
  rw [fiberAct_apply, conjAlgEquiv_apply]
  change (u * M.unit (pairCenter p)).val * M.pull (ρ.act_one (pairCenter p)) w *
      ((u * M.unit (pairCenter p))⁻¹).val = u.val * w * (u⁻¹).val
  rw [Units.val_mul, mul_inv_rev, Units.val_mul, mul_assoc u.val,
    ← mul_assoc (u.val * _), mul_assoc u.val, hone w]

theorem fiberScalar_comm_of_mem_ker {z : (C (pairCenter p))ˣ}
    (hz : z.val ∈ Subalgebra.center F (C (pairCenter p)))
    {x : Fiber D p} (hx : x ∈ (fiberAct D p).ker) :
    x * fiberScalar D p z = fiberScalar D p z * x := by
  have hpull_z : M.pull (pairStab_fix_center D p x.g) z.val = z.val := by
    have hfix : x.a.val * M.pull (pairStab_fix_center D p x.g) z.val * (x.a⁻¹).val = z.val :=
      AlgEquiv.congr_fun (MonoidHom.mem_ker.mp hx) z.val
    have h1 : M.pull (pairStab_fix_center D p x.g) z.val = (x.a⁻¹).val * z.val * x.a.val := by
      have hm := congrArg (fun w => (x.a⁻¹).val * w * x.a.val) hfix
      simpa only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using hm
    rw [h1, (Subalgebra.mem_center_iff (R := F)).mp hz (x.a⁻¹).val, mul_assoc,
      Units.inv_mul, mul_one]
  have hsend_z : M.send (pairStab_fix_center D p x.g) z = z := Units.ext hpull_z
  have hcomm_z : ∀ u : (C (pairCenter p))ˣ, u * z = z * u := fun u =>
    Units.ext ((Subalgebra.mem_center_iff (R := F)).mp hz u.val)
  rw [fiberScalar_mul]
  apply Fiber.ext
  · exact mul_one x.g
  · change M.mul (pairStab_fix_center D p x.g) (ρ.act_one (pairCenter p)) x.a
      (z * M.unit (pairCenter p)) = z * x.a
    unfold Motion.mul
    rw [map_mul, hsend_z, ← mul_assoc, hcomm_z x.a, mul_assoc, mul_assoc, ← mul_assoc x.a]
    exact congrArg (z * ·) (M.mul_unit (pairStab_fix_center D p x.g) x.a)

theorem ratio_mem_center_of_mem_ker {x y : Fiber D p}
    (hx : x ∈ (fiberAct D p).ker) (hy : y ∈ (fiberAct D p).ker) (hg : x.g = y.g) :
    (x.a * y.a⁻¹).val ∈ Subalgebra.center F (C (pairCenter p)) := by
  rw [Subalgebra.mem_center_iff]
  intro w
  have hx' : x.a.val * M.pull (pairStab_fix_center D p x.g) w * (x.a⁻¹).val = w :=
    AlgEquiv.congr_fun (MonoidHom.mem_ker.mp hx) w
  have hy' : y.a.val * M.pull (pairStab_fix_center D p x.g) w * (y.a⁻¹).val = w := by
    have h := AlgEquiv.congr_fun (MonoidHom.mem_ker.mp hy) w
    have hcast : ∀ (g' : pairStab D p) (eg : y.g = g'),
        y.a.val * M.pull (pairStab_fix_center D p g') w * (y.a⁻¹).val = w := by
      rintro g' rfl
      exact h
    exact hcast x.g hg.symm
  set u := M.pull (pairStab_fix_center D p x.g) w
  have h1 : x.a.val * u = w * x.a.val := by
    have hm := congrArg (· * x.a.val) hx'
    simpa only [mul_assoc, Units.inv_mul, mul_one] using hm
  have h2 : u * (y.a⁻¹).val = (y.a⁻¹).val * w := by
    have hm := congrArg ((y.a⁻¹).val * ·) hy'
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hm
  change w * (x.a.val * (y.a⁻¹).val) = (x.a.val * (y.a⁻¹).val) * w
  calc
    w * (x.a.val * (y.a⁻¹).val) = (w * x.a.val) * (y.a⁻¹).val := (mul_assoc _ _ _).symm
    _ = (x.a.val * u) * (y.a⁻¹).val := by rw [← h1]
    _ = x.a.val * (u * (y.a⁻¹).val) := mul_assoc _ _ _
    _ = x.a.val * ((y.a⁻¹).val * w) := by rw [h2]
    _ = (x.a.val * (y.a⁻¹).val) * w := (mul_assoc _ _ _).symm

variable [∀ i, Finite (C i)]

/-- Subgroup of the fiber group corresponding to the first leaf of `p`. -/
def leafLift₁ : Subgroup (Fiber D p) where
  carrier := {x | x.a ∈ D.S p.1.1 x.g.val}
  one_mem' := D.one p.1.1
  mul_mem' := fun {x y} hx hy =>
    mem_S_mul_of_fix D (pairStab_fix_fst D p x.g) (pairStab_fix_center D p y.g) hx hy
  inv_mem' := fun {x} hx =>
    mem_S_inv_of_fix D (pairStab_fix_fst D p x.g) (pairStab_fix_center D p x.g⁻¹) hx
      (congrArg Fiber.a (mul_inv_cancel x))

/-- Subgroup of the fiber group corresponding to the second leaf of `p`. -/
def leafLift₂ : Subgroup (Fiber D p) where
  carrier := {x | x.a ∈ castSet p.2.symm (D.S p.1.2 x.g.val)}
  one_mem' := (pairSource_one D p).2
  mul_mem' := by
    intro x y hx hy
    have ht : ∀ (i : I) (e : c p.1.2 = i)
        (p1 : ρ.act i x.g.val = i) (p2 : ρ.act i y.g.val = i)
        (u v : (C i)ˣ),
        u ∈ castSet e (D.S p.1.2 x.g.val) → v ∈ castSet e (D.S p.1.2 y.g.val) →
        M.mul p1 p2 u v ∈ castSet e (D.S p.1.2 (x.g.val * y.g.val)) := by
      rintro i rfl p1 p2 u v hu hv
      exact mem_S_mul_of_fix D (pairStab_fix_snd D p x.g) p2 hu hv
    exact ht (pairCenter p) p.2.symm
      (pairStab_fix_center D p x.g) (pairStab_fix_center D p y.g) x.a y.a hx hy
  inv_mem' := by
    intro x hx
    have ha : (x * x⁻¹).a = M.unit (pairCenter p) := congrArg Fiber.a (mul_inv_cancel x)
    have ht : ∀ (i : I) (e : c p.1.2 = i)
        (p1 : ρ.act i x.g.val = i) (p2 : ρ.act i x.g.val⁻¹ = i)
        (u v : (C i)ˣ),
        u ∈ castSet e (D.S p.1.2 x.g.val) →
        M.mul p1 p2 u v = M.unit i →
        v ∈ castSet e (D.S p.1.2 x.g.val⁻¹) := by
      rintro i rfl p1 p2 u v hu huv
      exact mem_S_inv_of_fix D (pairStab_fix_snd D p x.g) p2 hu huv
    exact ht (pairCenter p) p.2.symm
      (pairStab_fix_center D p x.g) (pairStab_fix_center D p x.g⁻¹) x.a x⁻¹.a hx ha

variable [∀ i, IsSimpleRing (C i)]

/-- General lifting lemma from `H'` to centralizing elements of a fiber subgroup `L`
preserving a full center-spanning subalgebra `K`. -/
private theorem firstDerived_lift_general (K : Subalgebra F (C (pairCenter p)))
    (hspan : centerClosure K = ⊤) (L : Subgroup (Fiber D p))
    (hsurj : ∀ g : pairStab D p, ∃ a, (⟨g, a⟩ : Fiber D p) ∈ L)
    (hnorm : ∀ x ∈ L, ∀ b : C (pairCenter p), b ∈ K ↔ fiberAct D p x b ∈ K)
    (hunit : ∀ u : Kˣ, fiberScalar D p (Units.map K.val.toMonoidHom u) ∈ L) :
    firstDerived D p ≤ (L ⊓ (fiberAct D p).ker).map (fiberFst D p) := by
  rw [firstDerived, commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨as, has⟩ := hsurj s
  obtain ⟨at_, hat⟩ := hsurj t
  let α : Fiber D p := ⟨s, as⟩
  let β : Fiber D p := ⟨t, at_⟩
  let γ₀ : Fiber D p := ⁅α, β⁆
  have hγ₀L : γ₀ ∈ L := by
    change α * β * α⁻¹ * β⁻¹ ∈ L
    exact L.mul_mem (L.mul_mem (L.mul_mem has hat) (L.inv_mem has)) (L.inv_mem hat)
  let restrictK (x : Fiber D p) (hx : x ∈ L) : K ≃ₐ[F] K :=
    { toFun := fun b => ⟨fiberAct D p x b.val, (hnorm x hx b.val).mp b.property⟩
      invFun := fun b =>
        ⟨(fiberAct D p x).symm b.val,
          (hnorm x hx ((fiberAct D p x).symm b.val)).mpr (by
            rw [(fiberAct D p x).apply_symm_apply]
            exact b.property)⟩
      left_inv := fun b => Subtype.ext ((fiberAct D p x).symm_apply_apply b.val)
      right_inv := fun b => Subtype.ext ((fiberAct D p x).apply_symm_apply b.val)
      map_mul' := fun b₁ b₂ => Subtype.ext (map_mul (fiberAct D p x) b₁.val b₂.val)
      map_add' := fun b₁ b₂ => Subtype.ext (map_add (fiberAct D p x) b₁.val b₂.val)
      commutes' := fun r => Subtype.ext ((fiberAct D p x).commutes r) }
  let _ : IsSemisimpleRing K := isSemisimpleRing_of_centerClosure_eq_top hspan
  let _ : IsSimpleRing K := isSimpleRing_of_centerClosure_eq_top hspan
  let e := restrictK α has
  let f := restrictK β hat
  obtain ⟨u, hu⟩ := commutator_inner e.toRingEquiv f.toRingEquiv (fixes _) (fixes _)
  let uA : (C (pairCenter p))ˣ := Units.map K.val.toMonoidHom u
  let γ : Fiber D p := fiberScalar D p uA⁻¹ * γ₀
  have hγL : γ ∈ L := L.mul_mem (by simpa only [map_inv] using hunit u⁻¹) hγ₀L
  have hγg : fiberFst D p γ = ⁅s, t⁆ := by
    change (1 : pairStab D p) * (s * t * s⁻¹ * t⁻¹) = ⁅s, t⁆
    rw [one_mul, commutatorElement_def]
  have hγ_fix_K : ∀ b ∈ K, fiberAct D p γ b = b := by
    intro b hb
    have hγ₀_b : fiberAct D p γ₀ b = uA.val * b * (uA⁻¹).val := by
      have hcomm : fiberAct D p γ₀ =
          fiberAct D p α * fiberAct D p β * (fiberAct D p α)⁻¹ * (fiberAct D p β)⁻¹ := by
        dsimp [γ₀]
        rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
      rw [hcomm]
      exact congrArg Subtype.val (hu ⟨b, hb⟩)
    rw [map_mul, AlgEquiv.mul_apply, fiberAct_fiberScalar, conjAlgEquiv_apply, hγ₀_b]
    simp only [inv_inv, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
  have hγ_fix_Z : ∀ z ∈ Subalgebra.center F (C (pairCenter p)), fiberAct D p γ z = z := by
    intro z hz
    let _ : Field (Subalgebra.center F (C (pairCenter p))) := centerField (F := F)
    let restrictZ (x : Fiber D p) :
        Subalgebra.center F (C (pairCenter p)) ≃ₐ[F] Subalgebra.center F (C (pairCenter p)) :=
      { toFun := fun c =>
          ⟨fiberAct D p x c.val, (mem_center_map_iff (fiberAct D p x) c.val).mpr c.property⟩
        invFun := fun c =>
          ⟨(fiberAct D p x).symm c.val,
            (mem_center_map_iff (fiberAct D p x).symm c.val).mpr c.property⟩
        left_inv := fun c => Subtype.ext ((fiberAct D p x).symm_apply_apply c.val)
        right_inv := fun c => Subtype.ext ((fiberAct D p x).apply_symm_apply c.val)
        map_mul' := fun c₁ c₂ => Subtype.ext (map_mul (fiberAct D p x) c₁.val c₂.val)
        map_add' := fun c₁ c₂ => Subtype.ext (map_add (fiberAct D p x) c₁.val c₂.val)
        commutes' := fun r => Subtype.ext ((fiberAct D p x).commutes r) }
    have hγ₀_z : fiberAct D p γ₀ z = z := by
      have hcomm : fiberAct D p γ₀ =
          fiberAct D p α * fiberAct D p β * (fiberAct D p α)⁻¹ * (fiberAct D p β)⁻¹ := by
        dsimp [γ₀]
        rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
      rw [hcomm]
      exact congrArg Subtype.val
        (finiteField_algEquiv_commutator (restrictZ α) (restrictZ β) ⟨z, hz⟩)
    rw [map_mul, AlgEquiv.mul_apply, fiberAct_fiberScalar, conjAlgEquiv_apply, hγ₀_z,
      (Subalgebra.mem_center_iff (R := F)).mp hz (uA⁻¹).val, inv_inv, mul_assoc,
      Units.inv_mul, mul_one]
  have hγker : γ ∈ (fiberAct D p).ker := by
    rw [MonoidHom.mem_ker]
    ext w
    have hw : w ∈ (Subalgebra.center F (C (pairCenter p))).toSubmodule * K.toSubmodule :=
      (mem_centerClosure_iff K).mp (hspan.symm ▸ Algebra.mem_top)
    refine Submodule.mul_induction_on (C := fun v => fiberAct D p γ v = v) hw ?_ ?_
    · intro z hz b hb
      rw [map_mul, hγ_fix_Z z hz, hγ_fix_K b hb]
    · intro v₁ v₂ h₁ h₂
      rw [map_add, h₁, h₂]
  exact ⟨γ, ⟨hγL, hγker⟩, hγg⟩

theorem firstDerived_lift_leaf₁ (hspan : centerClosure (D.K p.1.1) = ⊤) :
    firstDerived D p ≤ (leafLift₁ D p ⊓ (fiberAct D p).ker).map (fiberFst D p) := by
  refine firstDerived_lift_general D p (D.K p.1.1) hspan (leafLift₁ D p) ?_ ?_ ?_
  · intro g
    exact ⟨D.U p.1.1 g.val, D.base p.1.1 g.val⟩
  · intro x hx b
    exact normal_of_mem_S_fix D (pairStab_fix_fst D p x.g) hx b
  · intro u
    change (Units.map (D.K p.1.1).val.toMonoidHom u * M.unit (pairCenter p)) ∈ D.S p.1.1 1
    apply D.of_ratio (D.one p.1.1)
    rw [mul_inv_cancel_right]
    exact u.val.property

theorem firstDerived_lift_leaf₂ (hspan : centerClosure (D.K p.1.2) = ⊤) :
    firstDerived D p ≤ (leafLift₂ D p ⊓ (fiberAct D p).ker).map (fiberFst D p) := by
  have hspan2 : centerClosure (castSubalgebra p.2.symm (D.K p.1.2)) = ⊤ := by
    rw [castSubalgebra_centerClosure, castSubalgebra_eq_top_iff]
    exact hspan
  refine firstDerived_lift_general D p (castSubalgebra p.2.symm (D.K p.1.2)) hspan2
    (leafLift₂ D p) ?_ ?_ ?_
  · intro g
    refine ⟨castUnit p.2.symm (D.U p.1.2 g.val), ?_⟩
    exact (castUnit_mem_castSet p.2.symm).mpr (D.base p.1.2 g.val)
  · intro x hx b
    have ht : ∀ (i : I) (e : c p.1.2 = i) (ep : ρ.act i x.g.val = i)
        (a : (C i)ˣ) (b' : C i),
        a ∈ castSet e (D.S p.1.2 x.g.val) →
        (b' ∈ castSubalgebra e (D.K p.1.2) ↔
          a.val * M.pull ep b' * (a⁻¹).val ∈ castSubalgebra e (D.K p.1.2)) := by
      rintro i rfl ep a b' ha
      exact normal_of_mem_S_fix D (pairStab_fix_snd D p x.g) ha b'
    exact ht (pairCenter p) p.2.symm (pairStab_fix_center D p x.g) x.a b hx
  · intro u
    have ht : ∀ (i : I) (e : c p.1.2 = i) (v : (castSubalgebra e (D.K p.1.2))ˣ),
        Units.map (castSubalgebra e (D.K p.1.2)).val.toMonoidHom v * M.unit i ∈
          castSet e (D.S p.1.2 1) := by
      rintro i rfl v
      apply D.of_ratio (D.one p.1.2)
      rw [mul_inv_cancel_right]
      exact v.val.property
    exact ht (pairCenter p) p.2.symm u

/-- Every element of `H''` admits a common centralizing lift in `pairSource D p g`. -/
theorem secondDerived_lift (hspan₁ : centerClosure (D.K p.1.1) = ⊤)
    (hspan₂ : centerClosure (D.K p.1.2) = ⊤) :
    secondDerived D p ≤
      ((leafLift₁ D p ⊓ leafLift₂ D p) ⊓ (fiberAct D p).ker).map (fiberFst D p) := by
  rw [secondDerived, Subgroup.map_le_iff_le_comap, commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨α₁, ⟨hα₁L, hα₁K⟩, hα₁g⟩ := firstDerived_lift_leaf₁ D p hspan₁ s.property
  obtain ⟨β₁, ⟨hβ₁L, hβ₁K⟩, hβ₁g⟩ := firstDerived_lift_leaf₁ D p hspan₁ t.property
  obtain ⟨α₂, ⟨hα₂L, hα₂K⟩, hα₂g⟩ := firstDerived_lift_leaf₂ D p hspan₂ s.property
  obtain ⟨β₂, ⟨hβ₂L, hβ₂K⟩, hβ₂g⟩ := firstDerived_lift_leaf₂ D p hspan₂ t.property
  have hzs : (α₁.a * α₂.a⁻¹).val ∈ Subalgebra.center F (C (pairCenter p)) :=
    ratio_mem_center_of_mem_ker D p hα₁K hα₂K (hα₁g.trans hα₂g.symm)
  have hzt : (β₁.a * β₂.a⁻¹).val ∈ Subalgebra.center F (C (pairCenter p)) :=
    ratio_mem_center_of_mem_ker D p hβ₁K hβ₂K (hβ₁g.trans hβ₂g.symm)
  let ζs := fiberScalar D p (α₁.a * α₂.a⁻¹)
  let ζt := fiberScalar D p (β₁.a * β₂.a⁻¹)
  have hαeq : α₁ = ζs * α₂ := by
    rw [fiberScalar_mul]
    apply Fiber.ext
    · exact hα₁g.trans hα₂g.symm
    · exact (inv_mul_cancel_right α₁.a α₂.a).symm
  have hβeq : β₁ = ζt * β₂ := by
    rw [fiberScalar_mul]
    apply Fiber.ext
    · exact hβ₁g.trans hβ₂g.symm
    · exact (inv_mul_cancel_right β₁.a β₂.a).symm
  have hζt_ker : ζt ∈ (fiberAct D p).ker := by
    rw [MonoidHom.mem_ker, fiberAct_fiberScalar]
    ext w
    rw [conjAlgEquiv_apply, AlgEquiv.one_apply,
      ((Subalgebra.mem_center_iff (R := F)).mp hzt w).symm,
      mul_assoc, Units.mul_inv, mul_one]
  have hcomm_s : ∀ x ∈ (fiberAct D p).ker, x * ζs = ζs * x := fun x hx =>
    fiberScalar_comm_of_mem_ker D p hzs hx
  have hcomm_t : ∀ x ∈ (fiberAct D p).ker, x * ζt = ζt * x := fun x hx =>
    fiberScalar_comm_of_mem_ker D p hzt hx
  have hcomm_s_inv : ∀ x ∈ (fiberAct D p).ker, x * ζs⁻¹ = ζs⁻¹ * x := by
    intro x hx
    have h := hcomm_s x⁻¹ ((fiberAct D p).ker.inv_mem hx)
    have hinv := congrArg Inv.inv h
    simpa only [mul_inv_rev, inv_inv] using hinv.symm
  have hcomm_t_inv : ∀ x ∈ (fiberAct D p).ker, x * ζt⁻¹ = ζt⁻¹ * x := by
    intro x hx
    have h := hcomm_t x⁻¹ ((fiberAct D p).ker.inv_mem hx)
    have hinv := congrArg Inv.inv h
    simpa only [mul_inv_rev, inv_inv] using hinv.symm
  have hceq : ⁅α₁, β₁⁆ = ⁅α₂, β₂⁆ := by
    rw [hαeq, hβeq, commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev]
    have h1 : ζs * α₂ * (ζt * β₂) = ζs * ζt * (α₂ * β₂) := by
      rw [mul_assoc ζs α₂, ← mul_assoc α₂ ζt β₂, hcomm_t α₂ hα₂K, mul_assoc ζt α₂ β₂,
        ← mul_assoc ζs ζt]
    have h2 : α₂⁻¹ * ζs⁻¹ * (β₂⁻¹ * ζt⁻¹) = ζs⁻¹ * ζt⁻¹ * (α₂⁻¹ * β₂⁻¹) := by
      rw [mul_assoc α₂⁻¹ ζs⁻¹, ← mul_assoc ζs⁻¹ β₂⁻¹ ζt⁻¹,
        ← hcomm_s_inv β₂⁻¹ ((fiberAct D p).ker.inv_mem hβ₂K),
        mul_assoc β₂⁻¹ ζs⁻¹ ζt⁻¹, ← mul_assoc α₂⁻¹ β₂⁻¹,
        ← mul_assoc (α₂⁻¹ * β₂⁻¹) ζs⁻¹ ζt⁻¹,
        hcomm_s_inv (α₂⁻¹ * β₂⁻¹) ((fiberAct D p).ker.mul_mem
          ((fiberAct D p).ker.inv_mem hα₂K) ((fiberAct D p).ker.inv_mem hβ₂K)),
        mul_assoc ζs⁻¹ (α₂⁻¹ * β₂⁻¹) ζt⁻¹,
        hcomm_t_inv (α₂⁻¹ * β₂⁻¹) ((fiberAct D p).ker.mul_mem
          ((fiberAct D p).ker.inv_mem hα₂K) ((fiberAct D p).ker.inv_mem hβ₂K)),
        ← mul_assoc ζs⁻¹ ζt⁻¹]
    rw [h1, mul_assoc (ζs * ζt * (α₂ * β₂)), h2, mul_assoc (ζs * ζt) (α₂ * β₂),
      ← mul_assoc (α₂ * β₂) (ζs⁻¹ * ζt⁻¹),
      ← mul_assoc (α₂ * β₂) ζs⁻¹ ζt⁻¹,
      hcomm_s_inv (α₂ * β₂) ((fiberAct D p).ker.mul_mem hα₂K hβ₂K),
      mul_assoc ζs⁻¹ (α₂ * β₂) ζt⁻¹,
      hcomm_t_inv (α₂ * β₂) ((fiberAct D p).ker.mul_mem hα₂K hβ₂K),
      ← mul_assoc ζs⁻¹ ζt⁻¹,
      mul_assoc (ζs⁻¹ * ζt⁻¹),
      ← mul_assoc (ζs * ζt) (ζs⁻¹ * ζt⁻¹),
      mul_assoc ζs ζt (ζs⁻¹ * ζt⁻¹),
      ← mul_assoc ζt ζs⁻¹ ζt⁻¹,
      hcomm_s_inv ζt hζt_ker,
      mul_assoc ζs⁻¹ ζt ζt⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel, one_mul,
      ← mul_assoc (α₂ * β₂) α₂⁻¹ β₂⁻¹]
  have h1mem : ⁅α₁, β₁⁆ ∈ leafLift₁ D p := by
    rw [commutatorElement_def]
    exact (leafLift₁ D p).mul_mem ((leafLift₁ D p).mul_mem ((leafLift₁ D p).mul_mem hα₁L hβ₁L)
      ((leafLift₁ D p).inv_mem hα₁L)) ((leafLift₁ D p).inv_mem hβ₁L)
  have h2mem : ⁅α₁, β₁⁆ ∈ leafLift₂ D p := by
    rw [hceq, commutatorElement_def]
    exact (leafLift₂ D p).mul_mem ((leafLift₂ D p).mul_mem ((leafLift₂ D p).mul_mem hα₂L hβ₂L)
      ((leafLift₂ D p).inv_mem hα₂L)) ((leafLift₂ D p).inv_mem hβ₂L)
  have hkermem : ⁅α₁, β₁⁆ ∈ (fiberAct D p).ker := by
    rw [commutatorElement_def]
    exact (fiberAct D p).ker.mul_mem ((fiberAct D p).ker.mul_mem
      ((fiberAct D p).ker.mul_mem hα₁K hβ₁K) ((fiberAct D p).ker.inv_mem hα₁K))
      ((fiberAct D p).ker.inv_mem hβ₁K)
  refine ⟨⁅α₁, β₁⁆, ⟨⟨h1mem, h2mem⟩, hkermem⟩, ?_⟩
  change fiberFst D p (α₁ * β₁ * α₁⁻¹ * β₁⁻¹) = ⁅s.val, t.val⁆
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hα₁g, hβ₁g, commutatorElement_def]

theorem secondDerived_pairSource (hspan₁ : centerClosure (D.K p.1.1) = ⊤)
    (hspan₂ : centerClosure (D.K p.1.2) = ⊤) {g : pairStab D p} (hg : g ∈ secondDerived D p) :
    (pairSource D p g.val).Nonempty := by
  obtain ⟨x, ⟨⟨hx1, hx2⟩, _⟩, hxg⟩ := secondDerived_lift D p hspan₁ hspan₂ hg
  have hEq : x.g = g := hxg
  rw [← hEq]
  exact ⟨x.a, hx1, hx2⟩

/-- Membership in any cell `(p, q)` of the pair comparison table is invariant under left
multiplication by `H''`. -/
theorem pairTable_secondDerived_invariant (hspan₁ : centerClosure (D.K p.1.1) = ⊤)
    (hspan₂ : centerClosure (D.K p.1.2) = ⊤) (q : SameCenter c)
    {g : pairStab D p} (hg : g ∈ secondDerived D p) (t : G) :
    g.val * t ∈ pairTable D p q ↔ t ∈ pairTable D p q := by
  have step (h : pairStab D p) (hh : h ∈ secondDerived D p) (s : G)
      (hs : s ∈ pairTable D p q) : h.val * s ∈ pairTable D p q := by
    have hact : (pairAction D).act p (h.val * s) = q := by
      rw [(pairAction D).act_mul, show (pairAction D).act p h.val = p from h.property, hs.1]
    refine ⟨hact, ?_⟩
    obtain ⟨u, hu⟩ := secondDerived_pairSource D p hspan₁ hspan₂ hh
    obtain ⟨v, hv⟩ := hs.2
    have hmul : ∀ (r : SameCenter c) (er : (pairAction D).act p h.val = r),
        (pairTarget D r s).Nonempty → (pairTarget D p (h.val * s)).Nonempty := by
      rintro r rfl ⟨v', hv'⟩
      exact ⟨_, pairSource_mul_target D p hu hv'⟩
    exact hmul p h.property ⟨v, hv⟩
  constructor
  · intro hgt
    have hback := step g⁻¹ ((secondDerived D p).inv_mem hg) (g.val * t) hgt
    simpa only [Subgroup.coe_inv, inv_mul_cancel_left] using hback
  · exact step g hg t

end PairStabilizer

section IndexBound

variable {F G I Z X : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) (p : SameCenter c) [Fintype X]

/-- Twice applying `Operators.Escape.derived_index` bounds `[H : H'']` by `2 ^ (4 * |X|)`. -/
theorem secondDerived_index (π : G →* Equiv.Perm X) (hinj : Function.Injective π) :
    (secondDerived D p).index ≤ 2 ^ (4 * Fintype.card X) := by
  let _ := Finite.of_injective π hinj
  rw [secondDerived, Subgroup.index_map_subtype]
  have h1 : (firstDerived D p).index ≤ 2 ^ (2 * Fintype.card X) :=
    Operators.Escape.derived_index (π.comp (pairStab D p).subtype)
      (hinj.comp (pairStab D p).subtype_injective)
  have h2 : (commutator (firstDerived D p)).index ≤ 2 ^ (2 * Fintype.card X) :=
    Operators.Escape.derived_index
      (π.comp ((pairStab D p).subtype.comp (firstDerived D p).subtype))
      (hinj.comp ((pairStab D p).subtype_injective.comp (firstDerived D p).subtype_injective))
  refine (Nat.mul_le_mul h2 h1).trans_eq ?_
  rw [← pow_add, ← Nat.add_mul]

end IndexBound

section OrbitTable

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand}

/-- Pair comparison table restricted to the transitive orbit of a pair `p₀`. -/
def orbitPairTable (A : Demand P R x y d) (p₀ : SameCenter A.c) : Table G (PairOrbit A p₀) :=
  fun p q => pairTable A.rules p.1 q.1

theorem orbitPairTable_compatible (A : Demand P R x y d) (p₀ : SameCenter A.c) :
    Compatible (pairOrbitAction A p₀) (orbitPairTable A p₀) where
  moves _ _ _ hg := Subtype.ext hg.1
  ternary _ _ _ _ _ _ _ hg hh hk := (pairTable_compatible A.rules).ternary hg hh hk

/-- Every physical solution satisfies the orbit pair comparison table. -/
theorem solutions_subset_orbitPairTable (A : Demand P R x y d) (p₀ : SameCenter A.c) :
    solutions P R x y ⊆ Matches (pairOrbitAction A p₀) (orbitPairTable A p₀) := by
  rintro g ⟨p, r, h⟩ q
  exact ⟨rfl, _, correction_mem_pairTarget A h q.1⟩

/-- If `p₀` fails the identity target pair test, its orbit pair table is non-full. -/
theorem orbitPairTable_ne_univ_of_target_empty (A : Demand P R x y d) (p₀ : SameCenter A.c)
    (hempty : ¬ (pairTarget A.rules p₀ 1).Nonempty) :
    Matches (pairOrbitAction A p₀) (orbitPairTable A p₀) ≠ Set.univ := by
  intro hfull
  have h1 : (1 : G) ∈ Matches (pairOrbitAction A p₀) (orbitPairTable A p₀) :=
    hfull.symm ▸ Set.mem_univ 1
  exact hempty (h1 ⟨p₀, ⟨1, (pairAction A.rules).act_one p₀⟩⟩).2

/-- If `p₀` fails a source pair test at `g`, its orbit pair table is non-full. -/
theorem orbitPairTable_ne_univ_of_source_empty (A : Demand P R x y d) (p₀ : SameCenter A.c)
    {g : G} (hempty : ¬ (pairSource A.rules p₀ g).Nonempty) :
    Matches (pairOrbitAction A p₀) (orbitPairTable A p₀) ≠ Set.univ := by
  intro hfull
  have hg : g ∈ Matches (pairOrbitAction A p₀) (orbitPairTable A p₀) :=
    hfull.symm ▸ Set.mem_univ g
  have h1 : (1 : G) ∈ Matches (pairOrbitAction A p₀) (orbitPairTable A p₀) :=
    hfull.symm ▸ Set.mem_univ 1
  let q₀ : PairOrbit A p₀ := ⟨p₀, ⟨1, (pairAction A.rules).act_one p₀⟩⟩
  let q₁ : PairOrbit A p₀ := ⟨(pairAction A.rules).act p₀ g, ⟨g, rfl⟩⟩
  have hdiv := pairTarget_div_target A.rules (hg q₀).2 (h1 q₁).2 ((pairAction A.rules).act_one _)
  rw [inv_one, mul_one] at hdiv
  exact hempty hdiv

end OrbitTable

end GI.Auxiliary.SingleExponential.Components.Subfields
