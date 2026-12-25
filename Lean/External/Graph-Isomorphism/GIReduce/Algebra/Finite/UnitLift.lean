module

public import GITheory.Algebra.Finite.Units
public import GIReduce.Algebra.Finite.UnitAdjustment

@[expose] public section

/-!
# Computing unit lifts

A stable-range correction turns two linear preimages into a unit. A
further solve computes its inverse, so the returned value contains both
matrices. Surjectivity is needed only to guarantee unconditional success.
For any algebra homomorphism the procedure tests exact membership in the
image of its unit group.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module

variable {F A : Type*} [Field F] [DecidableEq F] [Ring A] [Algebra F A]
  {p k n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)
  (b : Basis (Fin n) F A)

def withInverse (a : A) (h : IsUnit a) : Aˣ :=
  let c := Coordinates.fromBasis b
  let x := (c.solve c (LinearMap.mulLeft F a) 1).getD 0
  have hx : a*x = 1 := c.solve_getD c (LinearMap.mulLeft F a) 1 (by
    obtain ⟨u,rfl⟩ := h
    exact ⟨↑u⁻¹,Units.mul_inv u⟩)
  ⟨a,x,hx,h.mul_left_cancel (by rw [← mul_assoc, hx, one_mul, mul_one])⟩

theorem withInverse_val (a : A) (h : IsUnit a) : (withInverse b a h).val = a := rfl

def adjust (x : A) : A := by
  let := b.equivFun.injective.decidableEq
  let : Algebra (ZMod p) A := Algebra.compHom A (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact unitAdjustment d b x

theorem adjust_valid (x y : A) : IsUnit (corrected x y (adjust d b x)) := by
  let := b.equivFun.injective.decidableEq
  let : Algebra (ZMod p) A := Algebra.compHom A (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact unitAdjustment_correct d b x y

def correctUnit (x y : A) : Aˣ :=
  withInverse b _ (adjust_valid d b x y)

theorem correctUnit_val (x y : A) :
    (correctUnit d b x y).val = corrected x y (adjust d b x) := rfl

section Pairs

variable {V : Type*} [AddCommGroup V] [Module F V] (c : Coordinates F V)
  (T S : A →ₗ[F] V) (v w : V)

def solvePair : Option Aˣ :=
  let a := Coordinates.fromBasis b
  (a.solve c T v).bind fun x => (a.solve c S w).map (correctUnit d b x)

theorem solvePair_some {u : Aˣ} (h : solvePair d b c T S v w = some u) :
    ∃ x y, T x = v ∧ S y = w ∧ correctUnit d b x y = u := by
  obtain ⟨x,hx,h'⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hy,he⟩ := Option.map_eq_some_iff.mp h'
  exact ⟨x,y,Coordinates.solve_some _ _ _ _ hx, Coordinates.solve_some _ _ _ _ hy,he⟩

theorem solvePair_none (h : solvePair d b c T S v w = none)
    (x y : A) (hx : T x = v) (hy : S y = w) : False := by
  let a := Coordinates.fromBasis b
  cases he : a.solve c T v with
  | none => exact a.solve_none c T v he x hx
  | some z =>
    have hn := Option.bind_eq_none_iff.mp h z he
    exact a.solve_none c S w (Option.map_eq_none_iff.mp hn) y hy

end Pairs

section Lift

variable {B : Type*} [Ring B] [Algebra F B] (c : Coordinates F B) (π : A →ₐ[F] B) (u : Bˣ)

def tryLiftUnit : Option Aˣ :=
  solvePair d b c π.toLinearMap π.toLinearMap u.val (↑u⁻¹ : B)

theorem tryLiftUnit_correct :
    match tryLiftUnit d b c π u with
    | none => ¬∃ v : Aˣ, π v.val = u.val
    | some v => π v.val = u.val := by
  cases h : tryLiftUnit d b c π u with
  | none =>
    rintro ⟨v,hv⟩
    refine solvePair_none d b c π.toLinearMap π.toLinearMap _ _ h v.val (↑v⁻¹ : A) hv ?_
    apply u.isUnit.mul_left_cancel
    change (u : B) * π (↑v⁻¹ : A) = (u : B) * ↑u⁻¹
    rw [Units.mul_inv, ← hv, ← map_mul, Units.mul_inv, map_one]
  | some v =>
    obtain ⟨x,y,hx,hy,rfl⟩ :=
      solvePair_some d b c π.toLinearMap π.toLinearMap _ _ h
    change π x = u.val at hx
    change π y = ↑u⁻¹ at hy
    change π (correctUnit d b x y).val = u.val
    rw [correctUnit_val, corrected, map_add, map_mul, map_sub, map_mul, map_one, hx, hy,
      Units.mul_inv, sub_self, zero_mul, add_zero]

def liftUnit : Aˣ := (tryLiftUnit d b c π u).getD 1

theorem liftUnit_correct (hπ : Function.Surjective π) : π (liftUnit d b c π u).val = u.val := by
  have he := tryLiftUnit_correct d b c π u
  rw [liftUnit]
  cases h : tryLiftUnit d b c π u with
  | none =>
    obtain ⟨x,hx⟩ := hπ u.val
    obtain ⟨y,hy⟩ := hπ (↑u⁻¹ : B)
    exact (solvePair_none d b c π.toLinearMap π.toLinearMap _ _ h x y hx hy).elim
  | some v => rw [h] at he; exact he

end Lift

end GI.FiniteAlgebra
