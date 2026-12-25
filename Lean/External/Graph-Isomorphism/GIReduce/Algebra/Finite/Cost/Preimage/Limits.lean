module

public import GIReduce.Algebra.Finite.Cost.Preimage.Detect
public import GIReduce.Algebra.Finite.Cost.Bounds.Accounting

@[expose] public section

/-!
# Uniform terminal charges throughout a reserved recursion

All target coordinates of the additive service fit the current width.
For multiplicative transport the stabilizer rank can instead be as
large as the number of probes on the operator algebra.
-/

namespace GI.FiniteAlgebra

namespace AdditiveProgram

@[gcongr] theorem units_mono {d d' b b' k k' e e' p p' : ℕ} (hd : d ≤ d') (hb : b ≤ b')
    (hk : k ≤ k') (he : e ≤ e') (hp : p ≤ p') :
    units d b k e p ≤ units d' b' k' e' p' := by
  unfold units
  gcongr

@[gcongr] theorem fullUnits_mono {d d' b b' m m' k k' e e' p p' : ℕ} (hd : d ≤ d')
    (hb : b ≤ b') (hm : m ≤ m') (hk : k ≤ k') (he : e ≤ e') (hp : p ≤ p') :
    fullUnits d b m k e p ≤ fullUnits d' b' m' k' e' p' := by
  unfold fullUnits correctionUnits
  gcongr

end AdditiveProgram

namespace Dispatch.Cost.Fibers

open scoped IsMulCommutative

def powerLimit (p d b g : ℕ) :=
  ScalarProgram.completeUnits d b g (ScalarProgram.prepareUnits d g (ScalarProgram.operatorBits p (b^2)))

def limit (p d b g : ℕ) :=
  AdditiveProgram.detectUnits d b g +
    ((g + (AdditiveProgram.units d b g b p + powerLimit p d b g)) +
      AdditiveProgram.fullUnits d b g (d*d) b p)

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P} {c : Capacity P} {h : ℕ}

def detection (e : Fits c N h) (x : Affine N) :
    Fee (AdditiveProgram.detectUnits (Fintype.card P) c.b c.g) :=
  ⟨_,(AdditiveProgram.detect_spec N.coords x.f N.π N.faithful N.points N.full N.gens
    e.points e.count).bound⟩

def additive (e : Fits c N h) (x : Affine N) :
    Fee (AdditiveProgram.units (Fintype.card P) c.b c.g c.b p) :=
  ⟨_,(AdditiveProgram.additive_spec N.coords N.π N.points x.f N.gens x.target
      e.points e.count).bound.trans
    (AdditiveProgram.units_mono le_rfl le_rfl le_rfl ((le_max_right _ _).trans e.width) le_rfl)⟩

def full (e : Fits c N h) (x : Affine N) :
    let d := Fintype.card P
    Fee (AdditiveProgram.fullUnits d c.b c.g (d*d) c.b p) := by
  have hd := (NormalList.derived_correct N.π N.points N.gens N.faithful N.full
    N.generated 1).trans (Subgroup.derivedSeries_one N.G)
  have hl := NormalList.derived_length N.π N.points N.gens N.faithful N.full 1
  rw [Nat.card_eq_fintype_card] at hl
  exact ⟨_,(AdditiveProgram.full_spec N.coords N.π N.points x.f _ hd N.gens x.target
    e.points e.count hl).bound.trans (AdditiveProgram.fullUnits_mono le_rfl le_rfl le_rfl
      le_rfl ((le_max_right _ _).trans e.width) le_rfl)⟩

def choose (e : Fits c N h) (hs : N.action.Scalar) : Fee c.g :=
  let _ := (data N).decEq
  ⟨_,(ScalarProgram.nontrivial_spec N.action.character N.gens).bound.trans e.count⟩

def power (e : Fits c N h) (hs : N.action.Scalar) (y : N.action.operatorsˣ)
    (m : ℕ) (hm : m < 2^ScalarProgram.operatorBits p (c.b^2)) :
    Fee (powerLimit p (Fintype.card P) c.b c.g) :=
  let _ := (data N).decEq
  ⟨_,(ScalarProgram.powered_spec N.π N.faithful N.points N.full N.gens N.action.character
    y e.points e.count hm).bound⟩

end Dispatch.Cost.Fibers
end GI.FiniteAlgebra
