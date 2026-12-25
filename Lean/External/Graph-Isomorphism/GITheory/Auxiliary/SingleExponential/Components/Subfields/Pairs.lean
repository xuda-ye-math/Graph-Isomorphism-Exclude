module

public import GITheory.Auxiliary.SingleExponential.Components.Common.Pass
public import GITheory.Auxiliary.SingleExponential.Components.Local
public import GITheory.Auxiliary.SingleExponential.Components.Subfields.Linear

@[expose] public section

/-!
# Simultaneous comparisons on ordered pairs of same-center leaves

When every leaf kernel has full center closure, ordered pairs of leaves
sharing a common center can be compared simultaneously in that corner.
Each source or target test reduces to finding a unit translating the
intersected kernel onto the intersection of the two translated spaces.
The target tests form a compatible table over the pair action that
contains all physical solutions and is full iff every identity-target
and generator-source pair test succeeds. If all pair tests succeed while
common tests fail, some same-center pair has unequal kernels, and its
transitive orbit yields a center-closed necessary demand of size at most
`n^2`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Subfields

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open Ideals Aggregate Module

section Casts

variable {F I : Type*} [Field F] {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]

/-- Transport a corner algebra equivalence along an index equality. -/
def castAlgEquiv {i j : I} (h : i = j) : C i ≃ₐ[F] C j := by
  subst h
  exact AlgEquiv.refl

/-- Transport a subalgebra along an index equality. -/
def castSubalgebra {i j : I} (h : i = j) (K : Subalgebra F (C i)) : Subalgebra F (C j) := by
  subst h
  exact K

/-- Transport a unit along an index equality. -/
def castUnit {i j : I} (h : i = j) (u : (C i)ˣ) : (C j)ˣ := by
  subst h
  exact u

/-- Transport a set of units along an index equality. -/
def castSet {i j : I} (h : i = j) (S : Set (C i)ˣ) : Set (C j)ˣ := by
  subst h
  exact S

/-- Transport a subalgebra equivalence along an index equality. -/
def castSubalgebra_equiv {i j : I} (h : i = j) (K : Subalgebra F (C i)) :
    K ≃ₐ[F] castSubalgebra h K := by
  subst h
  exact AlgEquiv.refl

@[simp] theorem castAlgEquiv_rfl {i : I} :
    castAlgEquiv (F := F) (C := C) (rfl : i = i) = AlgEquiv.refl := rfl

@[simp] theorem castSubalgebra_rfl {i : I} (K : Subalgebra F (C i)) :
    castSubalgebra (F := F) (rfl : i = i) K = K := rfl

@[simp] theorem castUnit_rfl {i : I} (u : (C i)ˣ) :
    castUnit (C := C) (rfl : i = i) u = u := rfl

@[simp] theorem castSet_rfl {i : I} (S : Set (C i)ˣ) :
    castSet (C := C) (rfl : i = i) S = S := rfl

theorem castUnit_mem_castSet {i j : I} (h : i = j) {u : (C i)ˣ} {S : Set (C i)ˣ} :
    castUnit h u ∈ castSet h S ↔ u ∈ S := by
  subst h
  rfl

theorem castUnit_mul {i j : I} (h : i = j) (u v : (C i)ˣ) :
    castUnit h (u * v) = castUnit h u * castUnit h v := by
  subst h
  rfl

theorem castUnit_inv {i j : I} (h : i = j) (u : (C i)ˣ) :
    castUnit h u⁻¹ = (castUnit h u)⁻¹ := by
  subst h
  rfl

theorem castAlgEquiv_unit {i j : I} (h : i = j) (u : (C i)ˣ) :
    castAlgEquiv (F := F) h u.val = (castUnit h u).val := by
  subst h
  rfl

theorem castSubalgebra_centerClosure {i j : I} (h : i = j) (K : Subalgebra F (C i)) :
    centerClosure (castSubalgebra h K) = castSubalgebra h (centerClosure K) := by
  subst h
  rfl

theorem castSubalgebra_eq_top_iff {i j : I} (h : i = j) (K : Subalgebra F (C i)) :
    castSubalgebra h K = ⊤ ↔ K = ⊤ := by
  subst h
  rfl

end Casts

section SingleLeaf

variable {F G I Z : Type*} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c)

/-- Standard target representative at `(z, g)`. -/
def targetAnchor (z : Z) (g : G) : (C (c z))ˣ :=
  M.mul (D.step z g) (ρ.act_one _) (D.U z g) (D.V (σ.act z g))

theorem targetAnchor_mem (z : Z) (g : G) : targetAnchor D z g ∈ D.T z g :=
  ⟨D.U z g, D.base z g, rfl⟩

variable [∀ i, Finite (C i)]

/-- Any element of `D.S z g` conjugates `D.K (σ.act z g)` to `D.K z`. -/
theorem normal_of_mem_S {z : Z} {g : G} {a : (C (c z))ˣ} (ha : a ∈ D.S z g)
    (x : C (c (σ.act z g))) :
    x ∈ D.K (σ.act z g) ↔ a.val * M.pull (D.step z g) x * (a⁻¹).val ∈ D.K z := by
  let k : (C (c z))ˣ := a * (D.U z g)⁻¹
  have hk : k.val ∈ D.K z := ha
  have hkinv : (k⁻¹).val ∈ D.K z := Projection.inverse_mem (D.K z) hk
  have heq : a.val * M.pull (D.step z g) x * (a⁻¹).val =
      k.val * ((D.U z g).val * M.pull (D.step z g) x * ((D.U z g)⁻¹).val) * (k⁻¹).val := by
    change a.val * M.pull (D.step z g) x * (a⁻¹).val =
      (a * (D.U z g)⁻¹).val * ((D.U z g).val * M.pull (D.step z g) x * ((D.U z g)⁻¹).val) *
        ((a * (D.U z g)⁻¹)⁻¹).val
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  rw [D.normal z g x, heq]
  constructor
  · intro hy
    exact (D.K z).mul_mem ((D.K z).mul_mem hk hy) hkinv
  · intro hy
    have hback := (D.K z).mul_mem ((D.K z).mul_mem hkinv hy) hk
    simpa only [mul_assoc, Units.inv_mul, Units.mul_inv, mul_one,
      Units.inv_mul_cancel_left] using hback

theorem mem_T_iff_ratio (z : Z) (g : G) {b : (C (c z))ˣ} (hb : b ∈ D.T z g)
    (a : (C (c z))ˣ) : a ∈ D.T z g ↔ (a * b⁻¹).val ∈ D.K z := by
  obtain ⟨b', hb', rfl⟩ := hb
  constructor
  · rintro ⟨a', ha', rfl⟩
    rw [M.ratio]
    simp only [mul_inv_cancel, map_one, mul_one]
    exact D.ratio ha' hb'
  · intro hr
    let u := a * (M.mul (D.step z g) (ρ.act_one _) b' (D.V (σ.act z g)))⁻¹
    have hu : u.val ∈ D.K z := hr
    have ha' : u * b' ∈ D.S z g := by
      apply D.of_ratio hb'
      rwa [mul_inv_cancel_right]
    refine ⟨u * b', ha', ?_⟩
    dsimp only
    have heq : M.mul (D.step z g) (ρ.act_one _) (u * b') (D.V (σ.act z g)) =
        u * M.mul (D.step z g) (ρ.act_one _) b' (D.V (σ.act z g)) := by
      simp only [Motion.mul, mul_assoc]
    rw [heq]
    exact inv_mul_cancel_right a _

/-- Dividing two target witnesses ending at the same leaf yields a source witness. -/
theorem target_div_target {z w : Z} {g h : G} {a : (C (c z))ˣ} {b : (C (c w))ˣ}
    (ha : a ∈ D.T z g) (hb : b ∈ D.T w h) (heq : σ.act w h = σ.act z g)
    {binv : (C (c (σ.act z g)))ˣ}
    (hinv : M.mul ((D.step w h).trans (congrArg c heq)) (D.step (σ.act z g) h⁻¹) b binv =
      M.unit (c w)) :
    M.mul (D.step z g) (D.step (σ.act z g) h⁻¹) a binv ∈ D.S z (g * h⁻¹) := by
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨b'inv, hb'inv, hbinv'⟩ := D.inverse hb'
  have hcast : ∀ (v : Z) (ev : σ.act w h = v) (u : (C (c v))ˣ)
      (h1 : M.mul ((D.step w h).trans (congrArg c ev)) (D.step v h⁻¹)
        (M.mul (D.step w h) (ρ.act_one _) b' (D.V (σ.act w h))) u = M.unit (c w)),
      M.mul (ρ.act_one (c v)) (D.step v h⁻¹) (D.V v) u =
        castUnit (congrArg c ev) b'inv := by
    rintro v rfl u h1
    rw [castUnit_rfl]
    apply M.cancel_left (D.step w h) (D.step (σ.act w h) h⁻¹) b'
    have hassoc := M.assoc (D.step w h) (ρ.act_one _) (D.step (σ.act w h) h⁻¹) b'
      (D.V (σ.act w h)) u
    have hassoc' : M.mul (D.step w h) (D.step (σ.act w h) h⁻¹) b'
        (M.mul (ρ.act_one _) (D.step (σ.act w h) h⁻¹) (D.V (σ.act w h)) u) =
        M.mul ((D.step w h).trans rfl) (D.step (σ.act w h) h⁻¹)
          (M.mul (D.step w h) (ρ.act_one _) b' (D.V (σ.act w h))) u := by
      simpa only [mul_one, one_mul] using hassoc.symm
    exact (hassoc'.trans h1).trans hbinv'.symm
  have hprod : M.mul (ρ.act_one (c (σ.act z g))) (D.step (σ.act z g) h⁻¹)
      (D.V (σ.act z g)) binv = castUnit (congrArg c heq) b'inv :=
    hcast (σ.act z g) heq binv hinv
  have hassoc := M.assoc (D.step z g) (ρ.act_one _) (D.step (σ.act z g) h⁻¹) a'
    (D.V (σ.act z g)) binv
  have hrew : M.mul (D.step z g) (D.step (σ.act z g) h⁻¹)
      (M.mul (D.step z g) (ρ.act_one _) a' (D.V (σ.act z g))) binv =
      M.mul (D.step z g) (D.step (σ.act z g) h⁻¹) a' (castUnit (congrArg c heq) b'inv) := by
    rw [← hprod]
    simpa only [mul_one, one_mul] using hassoc
  rw [hrew]
  have hb'inv' : castUnit (congrArg c heq) b'inv ∈ D.S (σ.act z g) h⁻¹ := by
    have ht : ∀ (v : Z) (ev : σ.act w h = v),
        castUnit (congrArg c ev) b'inv ∈ D.S v h⁻¹ := by
      rintro v rfl
      exact hb'inv
    exact ht (σ.act z g) heq
  exact D.mul ha' hb'inv'

end SingleLeaf

section Pairs

variable {F G I Z : Type*} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}

/-- Ordered pairs of leaves located at the same center. -/
abbrev SameCenter (c : Z → I) := {p : Z × Z // c p.1 = c p.2}

/-- Common center of a same-center pair of leaves. -/
abbrev pairCenter (p : SameCenter c) : I := c p.1.1

/-- Induced right action of `G` on same-center ordered pairs. -/
def pairAction (D : Leaves M σ c) : RightAction G (SameCenter c) where
  act p g :=
    ⟨(σ.act p.1.1 g, σ.act p.1.2 g), by
      rw [D.equivariance, D.equivariance, p.2]⟩
  act_one p := Subtype.ext (Prod.ext (σ.act_one p.1.1) (σ.act_one p.1.2))
  act_mul p g h := Subtype.ext (Prod.ext (σ.act_mul p.1.1 g h) (σ.act_mul p.1.2 g h))

theorem pair_step (D : Leaves M σ c) (p : SameCenter c) (g : G) :
    ρ.act (pairCenter p) g = pairCenter ((pairAction D).act p g) :=
  D.step p.1.1 g

/-- Intersection of the two leaf kernels in their common corner. -/
def pairK (D : Leaves M σ c) (p : SameCenter c) : Subalgebra F (C (pairCenter p)) :=
  D.K p.1.1 ⊓ castSubalgebra p.2.symm (D.K p.1.2)

/-- Simultaneous source witnesses for a same-center pair at label `g`. -/
def pairSource (D : Leaves M σ c) (p : SameCenter c) (g : G) : Set (C (pairCenter p))ˣ :=
  D.S p.1.1 g ∩ castSet p.2.symm (D.S p.1.2 g)

/-- Simultaneous target witnesses for a same-center pair at label `g`. -/
def pairTarget (D : Leaves M σ c) (p : SameCenter c) (g : G) : Set (C (pairCenter p))ˣ :=
  D.T p.1.1 g ∩ castSet p.2.symm (D.T p.1.2 g)

/-- Right translate of a subalgebra as an `F`-submodule. -/
def translatedSpace {A : Type*} [Ring A] [Algebra F A] (K : Subalgebra F A) (u : Aˣ) :
    Submodule F A :=
  K.toSubmodule.comap (LinearMap.mulRight F (u⁻¹).val)

theorem mem_translatedSpace {A : Type*} [Ring A] [Algebra F A] (K : Subalgebra F A)
    (u : Aˣ) (x : A) : x ∈ translatedSpace K u ↔ x * (u⁻¹).val ∈ K := Iff.rfl

/-- Simultaneous source linear space in `C (pairCenter p)`. -/
def pairSourceSpace (D : Leaves M σ c) (p : SameCenter c) (g : G) :
    Submodule F (C (pairCenter p)) :=
  translatedSpace (D.K p.1.1) (D.U p.1.1 g) ⊓
    translatedSpace (castSubalgebra p.2.symm (D.K p.1.2))
      (castUnit p.2.symm (D.U p.1.2 g))

/-- Simultaneous target linear space in `C (pairCenter p)`. -/
def pairTargetSpace (D : Leaves M σ c) (p : SameCenter c) (g : G) :
    Submodule F (C (pairCenter p)) :=
  translatedSpace (D.K p.1.1) (targetAnchor D p.1.1 g) ⊓
    translatedSpace (castSubalgebra p.2.symm (D.K p.1.2))
      (castUnit p.2.symm (targetAnchor D p.1.2 g))

theorem mem_pairSource_iff (D : Leaves M σ c) (p : SameCenter c) (g : G)
    (a : (C (pairCenter p))ˣ) : a ∈ pairSource D p g ↔ a.val ∈ pairSourceSpace D p g := by
  rcases p with ⟨⟨z, y⟩, hzy⟩
  have h2 : a ∈ castSet hzy.symm (D.S y g) ↔
      a.val ∈ translatedSpace (castSubalgebra hzy.symm (D.K y))
        (castUnit hzy.symm (D.U y g)) := by
    have ht : ∀ (i : I) (e : c y = i) (u : (C i)ˣ),
        u ∈ castSet e (D.S y g) ↔
          u.val ∈ translatedSpace (castSubalgebra e (D.K y)) (castUnit e (D.U y g)) := by
      rintro i rfl u
      rfl
    exact ht (c z) hzy.symm a
  exact and_congr Iff.rfl h2

theorem pairSource_one (D : Leaves M σ c) (p : SameCenter c) :
    M.unit (pairCenter p) ∈ pairSource D p 1 := by
  rcases p with ⟨⟨z, y⟩, hzy⟩
  refine ⟨D.one z, ?_⟩
  have ht : ∀ (i : I) (e : c y = i), M.unit i ∈ castSet e (D.S y 1) := by
    rintro i rfl
    exact D.one y
  exact ht (c z) hzy.symm

theorem pairSource_mul (D : Leaves M σ c) (p : SameCenter c) {g h : G}
    {a : (C (pairCenter p))ˣ} {b : (C (pairCenter ((pairAction D).act p g)))ˣ}
    (ha : a ∈ pairSource D p g) (hb : b ∈ pairSource D ((pairAction D).act p g) h) :
    M.mul (D.step p.1.1 g) (D.step (σ.act p.1.1 g) h) a b ∈ pairSource D p (g * h) := by
  refine ⟨D.mul ha.1 hb.1, ?_⟩
  rcases p with ⟨⟨z, y⟩, hzy⟩
  have hzy' : c (σ.act y g) = c (σ.act z g) := by
    rw [D.equivariance, D.equivariance, hzy]
  have ht : ∀ (i j : I) (e1 : c y = i) (e2 : c (σ.act y g) = j)
      (p1 : ρ.act i g = j) (p2 : ρ.act j h = c (σ.act (σ.act z g) h))
      (u : (C i)ˣ) (v : (C j)ˣ),
      u ∈ castSet e1 (D.S y g) → v ∈ castSet e2 (D.S (σ.act y g) h) →
      M.mul p1 p2 u v ∈ castSet e1 (D.S y (g * h)) := by
    rintro i j rfl rfl p1 p2 u v hu hv
    rw [M.mul_end p1 p2 (D.step (σ.act y g) h)]
    exact D.mul hu hv
  exact ht (c z) (c (σ.act z g)) hzy.symm hzy'
    (D.step z g) (D.step (σ.act z g) h) a b ha.2 hb.2

theorem pairSource_mul_target (D : Leaves M σ c) (p : SameCenter c) {g h : G}
    {a : (C (pairCenter p))ˣ} {b : (C (pairCenter ((pairAction D).act p g)))ˣ}
    (ha : a ∈ pairSource D p g) (hb : b ∈ pairTarget D ((pairAction D).act p g) h) :
    M.mul (D.step p.1.1 g) (D.step (σ.act p.1.1 g) h) a b ∈ pairTarget D p (g * h) := by
  refine ⟨D.mul_target ha.1 hb.1, ?_⟩
  rcases p with ⟨⟨z, y⟩, hzy⟩
  have hzy' : c (σ.act y g) = c (σ.act z g) := by
    rw [D.equivariance, D.equivariance, hzy]
  have ht : ∀ (i j : I) (e1 : c y = i) (e2 : c (σ.act y g) = j)
      (p1 : ρ.act i g = j) (p2 : ρ.act j h = c (σ.act (σ.act z g) h))
      (u : (C i)ˣ) (v : (C j)ˣ),
      u ∈ castSet e1 (D.S y g) → v ∈ castSet e2 (D.T (σ.act y g) h) →
      M.mul p1 p2 u v ∈ castSet e1 (D.T y (g * h)) := by
    rintro i j rfl rfl p1 p2 u v hu hv
    rw [M.mul_end p1 p2 (D.step (σ.act y g) h)]
    exact D.mul_target hu hv
  exact ht (c z) (c (σ.act z g)) hzy.symm hzy'
    (D.step z g) (D.step (σ.act z g) h) a b ha.2 hb.2

variable [∀ i, Finite (C i)]

theorem mem_pairTarget_iff (D : Leaves M σ c) (p : SameCenter c) (g : G)
    (a : (C (pairCenter p))ˣ) : a ∈ pairTarget D p g ↔ a.val ∈ pairTargetSpace D p g := by
  rcases p with ⟨⟨z, y⟩, hzy⟩
  have h1 : a ∈ D.T z g ↔ a.val ∈ translatedSpace (D.K z) (targetAnchor D z g) :=
    mem_T_iff_ratio D z g (targetAnchor_mem D z g) a
  have h2 : a ∈ castSet hzy.symm (D.T y g) ↔
      a.val ∈ translatedSpace (castSubalgebra hzy.symm (D.K y))
        (castUnit hzy.symm (targetAnchor D y g)) := by
    have ht : ∀ (i : I) (e : c y = i) (u : (C i)ˣ),
        u ∈ castSet e (D.T y g) ↔
          u.val ∈ translatedSpace (castSubalgebra e (D.K y))
            (castUnit e (targetAnchor D y g)) := by
      rintro i rfl u
      exact mem_T_iff_ratio D y g (targetAnchor_mem D y g) u
    exact ht (c z) hzy.symm a
  exact and_congr h1 h2

theorem pairSource_ratio (D : Leaves M σ c) (p : SameCenter c) {g : G}
    {u v : (C (pairCenter p))ˣ} (hu : u ∈ pairSource D p g) (hv : v ∈ pairSource D p g) :
    (u * v⁻¹).val ∈ pairK D p := by
  rcases p with ⟨⟨z, y⟩, hzy⟩
  refine ⟨D.ratio hu.1 hv.1, ?_⟩
  have ht : ∀ (i : I) (e : c y = i) (u' v' : (C i)ˣ),
      u' ∈ castSet e (D.S y g) → v' ∈ castSet e (D.S y g) →
      (u' * v'⁻¹).val ∈ castSubalgebra e (D.K y) := by
    rintro i rfl u' v' hu' hv'
    exact D.ratio hu' hv'
  exact ht (c z) hzy.symm u v hu.2 hv.2

theorem pairTarget_ratio (D : Leaves M σ c) (p : SameCenter c) {g : G}
    {u v : (C (pairCenter p))ˣ} (hu : u ∈ pairTarget D p g) (hv : v ∈ pairTarget D p g) :
    (u * v⁻¹).val ∈ pairK D p := by
  rcases p with ⟨⟨z, y⟩, hzy⟩
  refine ⟨(mem_T_iff_ratio D z g hv.1 u).mp hu.1, ?_⟩
  have ht : ∀ (i : I) (e : c y = i) (u' v' : (C i)ˣ),
      u' ∈ castSet e (D.T y g) → v' ∈ castSet e (D.T y g) →
      (u' * v'⁻¹).val ∈ castSubalgebra e (D.K y) := by
    rintro i rfl u' v' hu' hv'
    exact (mem_T_iff_ratio D y g hv' u').mp hu'
  exact ht (c z) hzy.symm u v hu.2 hv.2

theorem normal_of_mem_pairSource (D : Leaves M σ c) (p : SameCenter c) {g : G}
    {u : (C (pairCenter p))ˣ} (hu : u ∈ pairSource D p g)
    (x : C (pairCenter ((pairAction D).act p g))) :
    x ∈ pairK D ((pairAction D).act p g) ↔
      u.val * M.pull (pair_step D p g) x * (u⁻¹).val ∈ pairK D p := by
  rcases p with ⟨⟨z, y⟩, hzy⟩
  have h1 := normal_of_mem_S D hu.1 x
  have hzy' : c (σ.act y g) = c (σ.act z g) := by
    rw [D.equivariance, D.equivariance, hzy]
  have h2 : x ∈ castSubalgebra hzy' (D.K (σ.act y g)) ↔
      u.val * M.pull (D.step z g) x * (u⁻¹).val ∈ castSubalgebra hzy.symm (D.K y) := by
    have ht : ∀ (i j : I) (e1 : c y = i) (e2 : c (σ.act y g) = j)
        (ep : ρ.act i g = j) (u' : (C i)ˣ) (x' : C j),
        u' ∈ castSet e1 (D.S y g) →
        (x' ∈ castSubalgebra e2 (D.K (σ.act y g)) ↔
          u'.val * M.pull ep x' * (u'⁻¹).val ∈ castSubalgebra e1 (D.K y)) := by
      rintro i j rfl rfl ep u' x' hu'
      exact normal_of_mem_S D hu' x'
    exact ht (c z) (c (σ.act z g)) hzy.symm hzy' (D.step z g) u x hu.2
  exact and_congr h1 h2

private theorem translate_inter {A : Type*} [Ring A] [Algebra F A] [Finite A]
    (K₁ K₂ : Subalgebra F A) (u₁ u₂ : Aˣ) {a : Aˣ}
    (ha : a.val ∈ translatedSpace K₁ u₁ ⊓ translatedSpace K₂ u₂) (x : A) :
    x ∈ K₁ ⊓ K₂ ↔ x * a.val ∈ translatedSpace K₁ u₁ ⊓ translatedSpace K₂ u₂ := by
  have step (K : Subalgebra F A) (u : Aˣ) (hau : a.val ∈ translatedSpace K u) :
      x ∈ K ↔ x * a.val ∈ translatedSpace K u := by
    rw [mem_translatedSpace] at hau ⊢
    constructor
    · intro hx
      rw [mul_assoc]
      exact K.mul_mem hx hau
    · intro hx
      have hinv : ((a * u⁻¹)⁻¹).val ∈ K := Projection.inverse_mem K hau
      have hm := K.mul_mem
        (show x * (a * u⁻¹).val ∈ K by simpa only [Units.val_mul, mul_assoc] using hx) hinv
      simpa only [mul_assoc, Units.mul_inv, mul_one] using hm
  exact and_congr (step K₁ u₁ ha.1) (step K₂ u₂ ha.2)

theorem pairSource_nonempty_iff_map (D : Leaves M σ c) (p : SameCenter c) (g : G) :
    (pairSource D p g).Nonempty ↔
      ∃ a : (C (pairCenter p))ˣ,
        (pairK D p).toSubmodule.map (LinearMap.mulRight F a.val) = pairSourceSpace D p g := by
  constructor
  · rintro ⟨a, ha⟩
    have ha' : a.val ∈ pairSourceSpace D p g := (mem_pairSource_iff D p g a).mp ha
    refine ⟨a, ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (translate_inter _ _ _ _ ha' y).mp hy
    · intro hx
      refine ⟨x * (a⁻¹).val, (translate_inter _ _ _ _ ha' (x * (a⁻¹).val)).mpr ?_, ?_⟩
      · change x * (a⁻¹).val * a.val ∈ pairSourceSpace D p g
        simpa only [mul_assoc, Units.inv_mul, mul_one] using hx
      · change x * (a⁻¹).val * a.val = x
        rw [mul_assoc, Units.inv_mul, mul_one]
  · rintro ⟨a, ha⟩
    refine ⟨a, (mem_pairSource_iff D p g a).mpr ?_⟩
    rw [← ha]
    exact ⟨1, (pairK D p).one_mem, one_mul a.val⟩

theorem pairTarget_nonempty_iff_map (D : Leaves M σ c) (p : SameCenter c) (g : G) :
    (pairTarget D p g).Nonempty ↔
      ∃ a : (C (pairCenter p))ˣ,
        (pairK D p).toSubmodule.map (LinearMap.mulRight F a.val) = pairTargetSpace D p g := by
  constructor
  · rintro ⟨a, ha⟩
    have ha' : a.val ∈ pairTargetSpace D p g := (mem_pairTarget_iff D p g a).mp ha
    refine ⟨a, ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (translate_inter _ _ _ _ ha' y).mp hy
    · intro hx
      refine ⟨x * (a⁻¹).val, (translate_inter _ _ _ _ ha' (x * (a⁻¹).val)).mpr ?_, ?_⟩
      · change x * (a⁻¹).val * a.val ∈ pairTargetSpace D p g
        simpa only [mul_assoc, Units.inv_mul, mul_one] using hx
      · change x * (a⁻¹).val * a.val = x
        rw [mul_assoc, Units.inv_mul, mul_one]
  · rintro ⟨a, ha⟩
    refine ⟨a, (mem_pairTarget_iff D p g a).mpr ?_⟩
    rw [← ha]
    exact ⟨1, (pairK D p).one_mem, one_mul a.val⟩

theorem pairSource_cancel (D : Leaves M σ c) (p : SameCenter c) {g h : G}
    {a : (C (pairCenter p))ˣ} {b : (C (pairCenter ((pairAction D).act p g)))ˣ}
    (ha : a ∈ pairSource D p g)
    (he : M.mul (D.step p.1.1 g) (D.step (σ.act p.1.1 g) h) a b ∈ pairSource D p (g * h)) :
    b ∈ pairSource D ((pairAction D).act p g) h := by
  refine ⟨D.cancel ha.1 he.1, ?_⟩
  rcases p with ⟨⟨z, y⟩, hzy⟩
  have hzy' : c (σ.act y g) = c (σ.act z g) := by
    rw [D.equivariance, D.equivariance, hzy]
  have ht : ∀ (i j : I) (e1 : c y = i) (e2 : c (σ.act y g) = j)
      (p1 : ρ.act i g = j) (p2 : ρ.act j h = c (σ.act (σ.act z g) h))
      (u : (C i)ˣ) (v : (C j)ˣ),
      u ∈ castSet e1 (D.S y g) →
      M.mul p1 p2 u v ∈ castSet e1 (D.S y (g * h)) →
      v ∈ castSet e2 (D.S (σ.act y g) h) := by
    rintro i j rfl rfl p1 p2 u v hu huv
    rw [M.mul_end p1 p2 (D.step (σ.act y g) h)] at huv
    exact D.cancel hu huv
  exact ht (c z) (c (σ.act z g)) hzy.symm hzy'
    (D.step z g) (D.step (σ.act z g) h) a b ha.2 he.2

theorem pairSource_inv (D : Leaves M σ c) (p : SameCenter c) {g : G}
    {a : (C (pairCenter p))ˣ} (ha : a ∈ pairSource D p g) :
    ∃ b ∈ pairSource D ((pairAction D).act p g) g⁻¹,
      M.mul (D.step p.1.1 g) (D.step (σ.act p.1.1 g) g⁻¹) a b = M.unit (pairCenter p) := by
  obtain ⟨b, hb⟩ := M.exists_inverse (D.step p.1.1 g) a
  rw [M.mul_end _ _ (D.step (σ.act p.1.1 g) g⁻¹)] at hb
  refine ⟨b, pairSource_cancel D p ha ?_, hb⟩
  rw [hb, mul_inv_cancel]
  exact pairSource_one D p

theorem pairTarget_div_target (D : Leaves M σ c) {p q : SameCenter c} {g h : G}
    (ha : (pairTarget D p g).Nonempty) (hb : (pairTarget D q h).Nonempty)
    (heq : (pairAction D).act q h = (pairAction D).act p g) :
    (pairSource D p (g * h⁻¹)).Nonempty := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have heq1 : σ.act q.1.1 h = σ.act p.1.1 g := congrArg (fun r => r.1.1) heq
  have heq2 : σ.act q.1.2 h = σ.act p.1.2 g := congrArg (fun r => r.1.2) heq
  have hpq : ρ.act (c q.1.1) h = c (σ.act p.1.1 g) := (D.step q.1.1 h).trans (congrArg c heq1)
  obtain ⟨u, hu⟩ := M.exists_inverse hpq b
  rw [M.mul_end hpq _ (D.step (σ.act p.1.1 g) h⁻¹)] at hu
  refine ⟨M.mul (D.step p.1.1 g) (D.step (σ.act p.1.1 g) h⁻¹) a u,
    target_div_target D ha.1 hb.1 heq1 hu, ?_⟩
  rcases p with ⟨⟨z₁, z₂⟩, hz⟩
  rcases q with ⟨⟨w₁, w₂⟩, hw⟩
  have hz' : c (σ.act z₂ g) = c (σ.act z₁ g) := by
    rw [D.equivariance, D.equivariance, hz]
  have ht : ∀ (i₁ j₁ k₁ : I)
      (ez : c z₂ = i₁) (ew : c w₂ = k₁) (ez' : c (σ.act z₂ g) = j₁)
      (p1 : ρ.act i₁ g = j₁) (p2 : ρ.act j₁ h⁻¹ = c (σ.act (σ.act z₁ g) h⁻¹))
      (q1 : ρ.act k₁ h = j₁) (q2 : ρ.act j₁ h⁻¹ = c (σ.act (σ.act z₁ g) h⁻¹))
      (a' : (C i₁)ˣ) (b' : (C k₁)ˣ) (u' : (C j₁)ˣ),
      a' ∈ castSet ez (D.T z₂ g) →
      b' ∈ castSet ew (D.T w₂ h) →
      M.mul q1 q2 b' u' = M.unit k₁ →
      M.mul p1 p2 a' u' ∈ castSet ez (D.S z₂ (g * h⁻¹)) := by
    rintro i₁ j₁ k₁ rfl rfl rfl p1 p2 q1 q2 a' b' u' ha' hb' hu'
    rw [M.mul_end p1 p2 (D.step (σ.act z₂ g) h⁻¹)]
    apply target_div_target D ha' hb' heq2
    rwa [M.mul_end q1 _ q2]
  exact ht (c z₁) (c (σ.act z₁ g)) (c w₁) hz.symm hw.symm hz'
    (D.step z₁ g) (D.step (σ.act z₁ g) h⁻¹)
    hpq (D.step (σ.act z₁ g) h⁻¹) a b u ha.2 hb.2 hu

/-- The compatible table of simultaneous target comparisons on same-center ordered pairs. -/
def pairTable (D : Leaves M σ c) : Table G (SameCenter c) :=
  fun p q => {g | (pairAction D).act p g = q ∧ (pairTarget D p g).Nonempty}

theorem pairTable_compatible (D : Leaves M σ c) : Compatible (pairAction D) (pairTable D) where
  moves _ _ _ hg := hg.1
  ternary := by
    intro p q r t g h k hg hh hk
    have hact : (pairAction D).act p (g * h⁻¹ * k) = t := by
      rw [(pairAction D).act_mul, (pairAction D).act_mul, hg.1, ← hh.1,
        (pairAction D).act_inv, hk.1]
    refine ⟨hact, ?_⟩
    have hgh : (pairSource D p (g * h⁻¹)).Nonempty :=
      pairTarget_div_target D hg.2 hh.2 (hh.1.trans hg.1.symm)
    obtain ⟨u, hu⟩ := hgh
    obtain ⟨v, hv⟩ := hk.2
    have hpq : (pairAction D).act p (g * h⁻¹) = q := by
      rw [(pairAction D).act_mul, hg.1, ← hh.1, (pairAction D).act_inv]
    have hmul : ∀ (s : SameCenter c) (es : (pairAction D).act p (g * h⁻¹) = s)
        (v' : (C (pairCenter s))ˣ),
        v' ∈ pairTarget D s k → (pairTarget D p (g * h⁻¹ * k)).Nonempty := by
      rintro s rfl v' hv'
      exact ⟨_, pairSource_mul_target D p hu hv'⟩
    exact hmul q hpq v hv

theorem pairSource_all_of_gens (D : Leaves M σ c) (l : List G) (hl : listGroup l = ⊤)
    (hs : ∀ g ∈ l, ∀ p : SameCenter c, (pairSource D p g).Nonempty)
    (g : G) (p : SameCenter c) : (pairSource D p g).Nonempty := by
  let H : Subgroup G :=
    { carrier := {g | ∀ p : SameCenter c, (pairSource D p g).Nonempty}
      one_mem' := fun p => ⟨_, pairSource_one D p⟩
      mul_mem' := by
        intro a b ha hb p
        obtain ⟨u, hu⟩ := ha p
        obtain ⟨v, hv⟩ := hb ((pairAction D).act p a)
        exact ⟨_, pairSource_mul D p hu hv⟩
      inv_mem' := by
        intro a ha p
        let q := (pairAction D).act p a⁻¹
        obtain ⟨u, hu⟩ := ha q
        obtain ⟨v, hv, _⟩ := pairSource_inv D q hu
        have hqp : (pairAction D).act q a = p := by
          dsimp [q]
          rw [← (pairAction D).act_mul, inv_mul_cancel, (pairAction D).act_one]
        have hcast : ∀ (r : SameCenter c) (er : (pairAction D).act q a = r),
            (pairSource D r a⁻¹).Nonempty := by
          rintro r rfl
          exact ⟨v, hv⟩
        exact hcast p hqp }
  have hle : listGroup l ≤ H := (Subgroup.closure_le H).mpr hs
  rw [hl] at hle
  exact hle (Subgroup.mem_top g) p

theorem pairTable_full_iff (D : Leaves M σ c) (l : List G) (hl : listGroup l = ⊤) :
    Matches (pairAction D) (pairTable D) = Set.univ ↔
      (∀ p : SameCenter c, (pairTarget D p 1).Nonempty) ∧
      (∀ g ∈ l, ∀ p : SameCenter c, (pairSource D p g).Nonempty) := by
  constructor
  · intro hfull
    have hall : ∀ g p, (pairTarget D p g).Nonempty := fun g p =>
      ((hfull.symm ▸ Set.mem_univ g : g ∈ Matches (pairAction D) (pairTable D)) p).2
    refine ⟨fun p => hall 1 p, fun g _ p => ?_⟩
    have hdiv := pairTarget_div_target D (hall g p) (hall 1 ((pairAction D).act p g))
      ((pairAction D).act_one _)
    simpa only [inv_one, mul_one] using hdiv
  · rintro ⟨ht, hs⟩
    apply Set.eq_univ_of_forall
    intro g p
    refine ⟨rfl, ?_⟩
    obtain ⟨u, hu⟩ := pairSource_all_of_gens D l hl hs g p
    obtain ⟨v, hv⟩ := ht ((pairAction D).act p g)
    have hmul := pairSource_mul_target D p hu hv
    rw [mul_one] at hmul
    exact ⟨_, hmul⟩

end Pairs

section CommonLink

variable {F G W Z : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {B : Family F G W} {σ : RightAction G Z} {c : Z → B.Center}
    (D : Leaves B.motion σ c)

/-- If all pair tests succeed and all leaves at each common center share the same kernel,
then the common generator-source and identity-target tests succeed. -/
theorem successful_of_all_pairs_and_eq_K (l : List G)
    (ht : ∀ p : SameCenter c, (pairTarget D p 1).Nonempty)
    (hs : ∀ g ∈ l, ∀ p : SameCenter c, (pairSource D p g).Nonempty)
    (heq : ∀ p : SameCenter c, D.K p.1.1 = castSubalgebra p.2.symm (D.K p.1.2)) :
    (∃ u, Common.Target D 1 u) ∧ ∀ g ∈ l, ∃ u, Common.Source D g u := by
  classical
  constructor
  · let u : ∀ i : B.Center, (Corner i)ˣ := fun i =>
      if h : ∃ z : Z, c z = i then castUnit h.choose_spec (D.V h.choose) else 1
    obtain ⟨w, hw, hcorr⟩ := B.corrections_surjective 1 u
    refine ⟨w, hw, fun y => ?_⟩
    have hex : ∃ z : Z, c z = c y := ⟨y, rfl⟩
    let z₀ := hex.choose
    have hz₀ : c z₀ = c y := hex.choose_spec
    have hu : B.correction (c y) hw = castUnit hz₀ (D.V z₀) := by
      rw [hcorr (c y)]
      simp only [u, hex, ↓reduceDIte, z₀]
    rw [hu]
    let p : SameCenter c := ⟨(z₀, y), hz₀⟩
    obtain ⟨a, ha1, ha2⟩ := ht p
    have hV : D.V z₀ ∈ D.T z₀ 1 := D.target z₀
    have hratio : (D.V z₀ * a⁻¹).val ∈ D.K z₀ :=
      (mem_T_iff_ratio D z₀ 1 ha1 (D.V z₀)).mp hV
    have hratio2 : (D.V z₀ * a⁻¹).val ∈ castSubalgebra hz₀.symm (D.K y) :=
      (heq p) ▸ hratio
    have hstep : ∀ (i : B.Center) (e : c y = i) (a' v' : (Corner i)ˣ),
        a' ∈ castSet e (D.T y 1) →
        (v' * a'⁻¹).val ∈ castSubalgebra e (D.K y) →
        castUnit e.symm v' ∈ D.T y 1 := by
      rintro i rfl a' v' ha' hv'
      exact (mem_T_iff_ratio D y 1 ha' v').mpr hv'
    exact hstep (c z₀) hz₀.symm a (D.V z₀) ha2 hratio2
  · intro g hg
    let u : ∀ i : B.Center, (Corner i)ˣ := fun i =>
      if h : ∃ z : Z, c z = i then castUnit h.choose_spec (D.U h.choose g) else 1
    obtain ⟨w, hw, hcorr⟩ := B.corrections_surjective g u
    refine ⟨w, hw, fun y => ?_⟩
    have hex : ∃ z : Z, c z = c y := ⟨y, rfl⟩
    let z₀ := hex.choose
    have hz₀ : c z₀ = c y := hex.choose_spec
    have hu : B.correction (c y) hw = castUnit hz₀ (D.U z₀ g) := by
      rw [hcorr (c y)]
      simp only [u, hex, ↓reduceDIte, z₀]
    rw [hu]
    let p : SameCenter c := ⟨(z₀, y), hz₀⟩
    obtain ⟨a, ha1, ha2⟩ := hs g hg p
    have hratio : (D.U z₀ g * a⁻¹).val ∈ D.K z₀ := D.ratio (D.base z₀ g) ha1
    have hratio2 : (D.U z₀ g * a⁻¹).val ∈ castSubalgebra hz₀.symm (D.K y) :=
      (heq p) ▸ hratio
    have hstep : ∀ (i : B.Center) (e : c y = i) (a' v' : (Corner i)ˣ),
        a' ∈ castSet e (D.S y g) →
        (v' * a'⁻¹).val ∈ castSubalgebra e (D.K y) →
        castUnit e.symm v' ∈ D.S y g := by
      rintro i rfl a' v' ha' hv'
      exact D.of_ratio ha' hv'
    exact hstep (c z₀) hz₀.symm a (D.U z₀ g) ha2 hratio2

theorem exists_ne_K_of_all_pairs_and_not_successful (l : List G)
    (ht : ∀ p : SameCenter c, (pairTarget D p 1).Nonempty)
    (hs : ∀ g ∈ l, ∀ p : SameCenter c, (pairSource D p g).Nonempty)
    (hfail : ¬ ((∃ u, Common.Target D 1 u) ∧ ∀ g ∈ l, ∃ u, Common.Source D g u)) :
    ∃ p : SameCenter c, D.K p.1.1 ≠ castSubalgebra p.2.symm (D.K p.1.2) := by
  by_contra h
  push Not at h
  exact hfail (successful_of_all_pairs_and_eq_K D l ht hs h)

end CommonLink

section PairOrbitDemand

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand}

/-- The `G`-orbit of a same-center pair `p₀` for a demand `A`. -/
abbrev PairOrbit (A : Demand P R x y d) (p₀ : SameCenter A.c) :=
  {p : SameCenter A.c // ∃ g : G, (pairAction A.rules).act p₀ g = p}

/-- Right action of `G` restricted to `PairOrbit A p₀`. -/
def pairOrbitAction (A : Demand P R x y d) (p₀ : SameCenter A.c) :
    RightAction G (PairOrbit A p₀) where
  act p g :=
    ⟨(pairAction A.rules).act p.1 g, by
      obtain ⟨h, hh⟩ := p.2
      exact ⟨h * g, by rw [(pairAction A.rules).act_mul, hh]⟩⟩
  act_one p := Subtype.ext ((pairAction A.rules).act_one p.1)
  act_mul p g h := Subtype.ext ((pairAction A.rules).act_mul p.1 g h)

theorem pairOrbitAction_trans (A : Demand P R x y d) (p₀ : SameCenter A.c) :
    ∀ p q : PairOrbit A p₀, ∃ g : G, (pairOrbitAction A p₀).act p g = q := by
  intro p q
  obtain ⟨gp, hgp⟩ := p.2
  obtain ⟨gq, hgq⟩ := q.2
  refine ⟨gp⁻¹ * gq, Subtype.ext ?_⟩
  change (pairAction A.rules).act p.1 (gp⁻¹ * gq) = q.1
  rw [← hgp, ← (pairAction A.rules).act_mul, ← mul_assoc, mul_inv_cancel, one_mul, hgq]

theorem card_pairOrbit_pos (A : Demand P R x y d) (p₀ : SameCenter A.c) :
    0 < Nat.card (PairOrbit A p₀) := by
  have _ : Nonempty (PairOrbit A p₀) := ⟨⟨p₀, ⟨1, (pairAction A.rules).act_one p₀⟩⟩⟩
  exact Nat.card_pos

theorem card_pairOrbit_le_sq (A : Demand P R x y d) (p₀ : SameCenter A.c) :
    Nat.card (PairOrbit A p₀) ≤ A.n ^ 2 := by
  have hinj : Function.Injective (fun p : PairOrbit A p₀ => p.1.1) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  have hle := Nat.card_le_card_of_injective _ hinj
  simpa only [Nat.card_prod, Nat.card_fin, sq] using hle

theorem correction_mem_pairSource (A : Demand P R x y d) {g : G} {p r : Wˣ}
    (h : Pass P R x x g p r) (q : SameCenter A.c) :
    (vertex P R d).correction (pairCenter q) (allowed d h) ∈ pairSource A.rules q g := by
  rcases q with ⟨⟨z₁, z₂⟩, hz⟩
  refine ⟨A.source h z₁, ?_⟩
  have h2 := A.source h z₂
  have ht : ∀ (j : (vertex P R d).Center) (ez : A.c z₂ = j),
      (vertex P R d).correction j (allowed d h) ∈ castSet ez (A.rules.S z₂ g) := by
    rintro j rfl
    exact h2
  exact ht (A.c z₁) hz.symm

theorem correction_mem_pairTarget (A : Demand P R x y d) {g : G} {p r : Wˣ}
    (h : Pass P R x y g p r) (q : SameCenter A.c) :
    (vertex P R d).correction (pairCenter q) (allowed d h) ∈ pairTarget A.rules q g := by
  rcases q with ⟨⟨z₁, z₂⟩, hz⟩
  refine ⟨A.target h z₁, ?_⟩
  have h2 := A.target h z₂
  have ht : ∀ (j : (vertex P R d).Center) (ez : A.c z₂ = j),
      (vertex P R d).correction j (allowed d h) ∈ castSet ez (A.rules.T z₂ g) := by
    rintro j rfl
    exact h2
  exact ht (A.c z₁) hz.symm

def rawPairDemand [IsSemisimpleRing (vertex P R d).coeff] (A : Demand P R x y d)
    (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (ht : ∀ p : SameCenter A.c, (pairTarget A.rules p 1).Nonempty)
    (hs : ∀ g : G, ∀ p : SameCenter A.c, (pairSource A.rules p g).Nonempty)
    (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    Demand P R x y d := by
  classical
  let O := PairOrbit A p₀
  let e : O ≃ Fin (Nat.card O) := Finite.equivFin O
  let actFin : RightAction G (Fin (Nat.card O)) :=
    { act := fun i g => e ((pairOrbitAction A p₀).act (e.symm i) g)
      act_one := fun i => by simp [(pairOrbitAction A p₀).act_one]
      act_mul := fun i g h => by simp [(pairOrbitAction A p₀).act_mul] }
  let cFin : Fin (Nat.card O) → (vertex P R d).Center := fun i => pairCenter (e.symm i).1
  let UFin : ∀ i, G → (Corner (cFin i))ˣ := fun i g => (hs g (e.symm i).1).choose
  let VFin : ∀ i, (Corner (cFin i))ˣ := fun i => (ht (e.symm i).1).choose
  have hUmem (i : Fin (Nat.card O)) (g : G) : UFin i g ∈ pairSource A.rules (e.symm i).1 g :=
    (hs g (e.symm i).1).choose_spec
  have hVmem (i : Fin (Nat.card O)) : VFin i ∈ pairTarget A.rules (e.symm i).1 1 :=
    (ht (e.symm i).1).choose_spec
  have hstep_eq (i : Fin (Nat.card O)) (g : G) :
      (e.symm (actFin.act i g)).1 = (pairAction A.rules).act (e.symm i).1 g := by
    change (e.symm (e ((pairOrbitAction A p₀).act (e.symm i) g))).1 = _
    rw [e.symm_apply_apply]
    rfl
  have heq_c (i : Fin (Nat.card O)) (g : G) :
      cFin (actFin.act i g) = (vertex P R d).labels.act (cFin i) g := by
    change pairCenter (e.symm (actFin.act i g)).1 = _
    rw [hstep_eq i g]
    exact A.rules.equivariance (e.symm i).1.1.1 g
  have hnormal_pair (i : Fin (Nat.card O)) (g : G)
      (a : Corner (cFin (actFin.act i g))) :
      a ∈ pairK A.rules (e.symm (actFin.act i g)).1 ↔
        (UFin i g).val * (vertex P R d).motion.pull (heq_c i g).symm a * ((UFin i g)⁻¹).val ∈
          pairK A.rules (e.symm i).1 := by
    have hpull_eq : ∀ (q : SameCenter A.c) (hq : (pairAction A.rules).act (e.symm i).1 g = q)
        (ep : (vertex P R d).labels.act (pairCenter (e.symm i).1) g = pairCenter q)
        (b : Corner (pairCenter q)),
        b ∈ pairK A.rules q ↔
          (UFin i g).val * (vertex P R d).motion.pull ep b * ((UFin i g)⁻¹).val ∈
            pairK A.rules (e.symm i).1 := by
      rintro q rfl ep b
      exact normal_of_mem_pairSource A.rules (e.symm i).1 (hUmem i g) b
    exact hpull_eq (e.symm (actFin.act i g)).1 (hstep_eq i g).symm (heq_c i g).symm a
  have hproper_p0 : centerClosure (pairK A.rules p₀) ≠ ⊤ := by
    have hK2 : centerClosure (castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) = ⊤ := by
      rw [castSubalgebra_centerClosure, castSubalgebra_eq_top_iff]
      exact hspan p₀.1.2
    obtain ⟨eK⟩ := kernelEquiv_of_trans A.rules A.trans p₀.1.1 p₀.1.2
    exact centerClosure_inf_ne_top_of_equiv (hspan p₀.1.1) hK2
      (eK.trans (castSubalgebra_equiv p₀.2.symm (A.rules.K p₀.1.2))) hne
  have hproper_all (i : Fin (Nat.card O)) : pairK A.rules (e.symm i).1 ≠ ⊤ := by
    intro htop
    have htop_cc : centerClosure (pairK A.rules (e.symm i).1) = ⊤ :=
      top_unique (htop.ge.trans (le_centerClosure _))
    let j0 : Fin (Nat.card O) := e ⟨p₀, ⟨1, (pairAction A.rules).act_one p₀⟩⟩
    obtain ⟨g, hg⟩ := pairOrbitAction_trans A p₀
      ⟨p₀, ⟨1, (pairAction A.rules).act_one p₀⟩⟩ (e.symm i)
    have hact : actFin.act j0 g = i := by
      change e ((pairOrbitAction A p₀).act (e.symm (e _)) g) = i
      rw [e.symm_apply_apply, hg, e.apply_symm_apply]
    have hmap : (pairK A.rules (e.symm (actFin.act j0 g)).1).map
        (((vertex P R d).motion.pull (heq_c j0 g).symm).trans
          (conjAlgEquiv (UFin j0 g))).toAlgHom = pairK A.rules (e.symm j0).1 := by
      ext b
      let eqv := ((vertex P R d).motion.pull (heq_c j0 g).symm).trans (conjAlgEquiv (UFin j0 g))
      obtain ⟨a, rfl⟩ := eqv.surjective b
      constructor
      · rintro ⟨a', ha', haa⟩
        rw [← eqv.injective haa]
        exact (hnormal_pair j0 g a').mp ha'
      · intro hb
        exact ⟨a, (hnormal_pair j0 g a).mpr hb, rfl⟩
    have hcc0 : centerClosure (pairK A.rules (e.symm j0).1) = ⊤ := by
      rw [← hmap, centerClosure_map_eq_top_iff, hact]
      exact htop_cc
    have hj0 : (e.symm j0).1 = p₀ := by
      dsimp [j0]
      rw [e.symm_apply_apply]
    rw [hj0] at hcc0
    exact hproper_p0 hcc0
  let rawLeaves : Leaves (vertex P R d).motion actFin cFin :=
    { equivariance := heq_c
      K := fun i => pairK A.rules (e.symm i).1
      proper := hproper_all
      U := UFin
      V := VFin
      identity := fun i =>
        pairSource_ratio A.rules (e.symm i).1 (pairSource_one A.rules (e.symm i).1) (hUmem i 1)
      product := fun i g h => by
        have h1 := hUmem i g
        have h2' := hUmem (actFin.act i g) h
        have h2 : ∀ (q : SameCenter A.c) (hq : (pairAction A.rules).act (e.symm i).1 g = q)
            (u : (Corner (pairCenter q))ˣ)
            (p1 : (vertex P R d).labels.act (pairCenter (e.symm i).1) g = pairCenter q)
            (p2 : (vertex P R d).labels.act (pairCenter q) h = cFin (actFin.act (actFin.act i g) h)),
            u ∈ pairSource A.rules q h →
            (vertex P R d).motion.mul p1 p2 (UFin i g) u ∈ pairSource A.rules (e.symm i).1 (g * h) := by
          rintro q rfl u p1 p2 hu
          rw [(vertex P R d).motion.mul_end p1 p2 (A.rules.step (A.action.act (e.symm i).1.1.1 g) h)]
          exact pairSource_mul A.rules (e.symm i).1 h1 hu
        have hmul := h2 (e.symm (actFin.act i g)).1 (hstep_eq i g).symm (UFin (actFin.act i g) h)
          (heq_c i g).symm (heq_c (actFin.act i g) h).symm h2'
        exact pairSource_ratio A.rules (e.symm i).1 hmul (hUmem i (g * h))
      normal := hnormal_pair }
  have htransFin : ∀ i j, ∃ g, actFin.act i g = j := by
    intro i j
    obtain ⟨g, hg⟩ := pairOrbitAction_trans A p₀ (e.symm i) (e.symm j)
    refine ⟨g, ?_⟩
    change e ((pairOrbitAction A p₀).act (e.symm i) g) = j
    rw [hg, e.apply_symm_apply]
  exact
    { n := Nat.card O
      pos := card_pairOrbit_pos A p₀
      action := actFin
      trans := htransFin
      c := cFin
      rules := rawLeaves
      source := fun {g p r} h i =>
        pairSource_ratio A.rules (e.symm i).1 (correction_mem_pairSource A h (e.symm i).1)
          (hUmem i g)
      target := fun {g p r} h i => by
        have hmem := correction_mem_pairTarget A h (e.symm i).1
        have hanchor : targetAnchor rawLeaves i g ∈ pairTarget A.rules (e.symm i).1 g := by
          have h1 := hUmem i g
          have h2' := hVmem (actFin.act i g)
          have h2 : ∀ (q : SameCenter A.c) (hq : (pairAction A.rules).act (e.symm i).1 g = q)
              (v : (Corner (pairCenter q))ˣ)
              (p1 : (vertex P R d).labels.act (pairCenter (e.symm i).1) g = pairCenter q),
              v ∈ pairTarget A.rules q 1 →
              (vertex P R d).motion.mul p1 ((vertex P R d).labels.act_one _) (UFin i g) v ∈
                pairTarget A.rules (e.symm i).1 g := by
            rintro q rfl v p1 hv
            have hm := pairSource_mul_target A.rules (e.symm i).1 h1 hv
            rw [mul_one] at hm
            rwa [(vertex P R d).motion.mul_end p1 ((vertex P R d).labels.act_one _)
              (A.rules.step (A.action.act (e.symm i).1.1.1 g) 1)]
          exact h2 (e.symm (actFin.act i g)).1 (hstep_eq i g).symm (VFin (actFin.act i g))
            (heq_c i g).symm h2'
        apply (mem_T_iff_ratio rawLeaves i g (targetAnchor_mem rawLeaves i g) _).mpr
        exact pairTarget_ratio A.rules (e.symm i).1 hmem hanchor }

theorem rawPairDemand_centerClosure_ne_top [IsSemisimpleRing (vertex P R d).coeff]
    (A : Demand P R x y d)
    (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (ht : ∀ p : SameCenter A.c, (pairTarget A.rules p 1).Nonempty)
    (hs : ∀ g : G, ∀ p : SameCenter A.c, (pairSource A.rules p g).Nonempty)
    (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    centerClosure ((rawPairDemand A hspan ht hs p₀ hne).rules.K
      (rawPairDemand A hspan ht hs p₀ hne).first) ≠ ⊤ := by
  let D₀ := rawPairDemand A hspan ht hs p₀ hne
  let e : PairOrbit A p₀ ≃ Fin (Nat.card (PairOrbit A p₀)) := Finite.equivFin (PairOrbit A p₀)
  let j0 : D₀.Index := e ⟨p₀, ⟨1, (pairAction A.rules).act_one p₀⟩⟩
  have hproper_p0 : centerClosure (pairK A.rules p₀) ≠ ⊤ := by
    have hK2 : centerClosure (castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) = ⊤ := by
      rw [castSubalgebra_centerClosure, castSubalgebra_eq_top_iff]
      exact hspan p₀.1.2
    obtain ⟨eK⟩ := kernelEquiv_of_trans A.rules A.trans p₀.1.1 p₀.1.2
    exact centerClosure_inf_ne_top_of_equiv (hspan p₀.1.1) hK2
      (eK.trans (castSubalgebra_equiv p₀.2.symm (A.rules.K p₀.1.2))) hne
  have hj0 : centerClosure (D₀.rules.K j0) ≠ ⊤ := by
    change centerClosure (pairK A.rules (e.symm (e ⟨p₀, _⟩)).1) ≠ ⊤
    rw [e.symm_apply_apply]
    exact hproper_p0
  exact centerClosure_ne_top_all D₀.rules D₀.trans hj0 D₀.first

/-- Construct a transitive, center-closed necessary demand on the orbit of a same-center pair
with unequal kernels when all pair tests succeed and every single-leaf kernel spans its corner. -/
def pairDemand [IsSemisimpleRing (vertex P R d).coeff] (A : Demand P R x y d)
    (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (ht : ∀ p : SameCenter A.c, (pairTarget A.rules p 1).Nonempty)
    (hs : ∀ g : G, ∀ p : SameCenter A.c, (pairSource A.rules p g).Nonempty)
    (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    Demand P R x y d :=
  enlargeDemand (rawPairDemand A hspan ht hs p₀ hne)
    (rawPairDemand_centerClosure_ne_top A hspan ht hs p₀ hne)

theorem pairDemand_n_le_sq [IsSemisimpleRing (vertex P R d).coeff] (A : Demand P R x y d)
    (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (ht : ∀ p : SameCenter A.c, (pairTarget A.rules p 1).Nonempty)
    (hs : ∀ g : G, ∀ p : SameCenter A.c, (pairSource A.rules p g).Nonempty)
    (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    (pairDemand A hspan ht hs p₀ hne).n ≤ A.n ^ 2 :=
  card_pairOrbit_le_sq A p₀

theorem pairDemand_size [IsSemisimpleRing (vertex P R d).coeff] (A : Demand P R x y d)
    (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (ht : ∀ p : SameCenter A.c, (pairTarget A.rules p 1).Nonempty)
    (hs : ∀ g : G, ∀ p : SameCenter A.c, (pairSource A.rules p g).Nonempty)
    (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2)) :
    (pairDemand A hspan ht hs p₀ hne).size = A.size := by
  dsimp [pairDemand, enlargeDemand, rawPairDemand, Demand.size]
  exact A.common _

theorem center_le_pairDemand [IsSemisimpleRing (vertex P R d).coeff] (A : Demand P R x y d)
    (hspan : ∀ i, centerClosure (A.rules.K i) = ⊤)
    (ht : ∀ p : SameCenter A.c, (pairTarget A.rules p 1).Nonempty)
    (hs : ∀ g : G, ∀ p : SameCenter A.c, (pairSource A.rules p g).Nonempty)
    (p₀ : SameCenter A.c)
    (hne : A.rules.K p₀.1.1 ≠ castSubalgebra p₀.2.symm (A.rules.K p₀.1.2))
    (i : (pairDemand A hspan ht hs p₀ hne).Index) :
    Subalgebra.center F (Corner ((pairDemand A hspan ht hs p₀ hne).c i)) ≤
      (pairDemand A hspan ht hs p₀ hne).rules.K i :=
  center_le_enlargeDemand (rawPairDemand A hspan ht hs p₀ hne)
    (rawPairDemand_centerClosure_ne_top A hspan ht hs p₀ hne) i

end PairOrbitDemand

end GI.Auxiliary.SingleExponential.Components.Subfields
