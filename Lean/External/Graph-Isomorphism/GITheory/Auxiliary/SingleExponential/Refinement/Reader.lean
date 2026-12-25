module

public import GITheory.Auxiliary.SingleExponential.Components.Side
public import GITheory.Auxiliary.Radical.Obstruction

@[expose] public section

/-!
# Recovering a residue without inverting a lift

Both the ordinary residue test and the matrix test admit a linear
readout. Multiplicativity is only required on elements preserving
the copy of the residue ring. Injectivity is only required on
coefficients. Both conditions persist after a side restriction.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Refinement

open Module GI.FiniteAlgebra GI.Auxiliary.Residue GI.Auxiliary.Projection
open GI.Auxiliary.SingleExponential.Components

variable {F G O W : Type*} [Field F] [Group G] [Ring O] [Algebra F O]
    [Ring W] [Algebra F W]

structure Reader (P : Family F G O) (W : Type*) [Ring W] [Algebra F W] where
  read : O →ₗ[F] W
  seen : O → Prop
  coeff : ∀ c ∈ P.coeff, seen c
  allowed : ∀ a p, P.allows a p → seen p.val
  one : read 1 = 1
  mul : ∀ {x y}, seen x → seen y → seen (x*y) ∧ read (x*y) = read x * read y
  faithful : ∀ {x y}, x ∈ P.coeff → y ∈ P.coeff → read x = read y → x = y

namespace Reader

variable {P Q : Family F G O} (d : Reader P W)

def direct (P : Family F G O) : Reader P O where
  read := LinearMap.id
  seen _ := True
  coeff _ _ := trivial
  allowed _ _ _ := trivial
  one := rfl
  mul _ _ := ⟨trivial,rfl⟩
  faithful _ _ e := e

def restrict (h : Q.coeff ≤ P.coeff) (r : ∀ g p, Q.allows g p → P.allows g p) :
    Reader Q W where
  read := d.read
  seen := d.seen
  coeff c e := d.coeff c (h e)
  allowed a p e := d.allowed a p (r a p e)
  one := d.one
  mul := d.mul
  faithful h₁ h₂ := d.faithful (h h₁) (h h₂)

def algebra : P.coeff →ₐ[F] W where
  toFun c := d.read c.val
  map_zero' := map_zero _
  map_one' := d.one
  map_add' _ _ := map_add _ _ _
  map_mul' x y := (d.mul (d.coeff x.val x.property) (d.coeff y.val y.property)).2
  commutes' a := by
    change d.read (algebraMap F O a) = _
    rw [Algebra.algebraMap_eq_smul_one,map_smul,d.one,Algebra.algebraMap_eq_smul_one]

theorem injective : Function.Injective d.algebra :=
  fun _ _ e => Subtype.ext (d.faithful (Subtype.property _) (Subtype.property _) e)

def equiv : P.coeff ≃ₐ[F] d.algebra.range := AlgEquiv.ofInjective d.algebra d.injective

theorem semisimple : IsSemisimpleRing d.algebra.range ↔ IsSemisimpleRing P.coeff :=
  d.equiv.toRingEquiv.isSemisimpleRing_iff.symm

variable [Finite O]

def unit {a : G} {p : Oˣ} (h : P.allows a p) : Wˣ where
  val := d.read p.val
  inv := d.read (p⁻¹).val
  val_inv := by
    rw [← (d.mul (d.allowed _ _ h) (d.allowed _ _ (P.inverse h))).2,Units.mul_inv,d.one]
  inv_val := by
    rw [← (d.mul (d.allowed _ _ (P.inverse h)) (d.allowed _ _ h)).2,Units.inv_mul,d.one]

theorem unit_mul {a b : G} {p q : Oˣ} (hp : P.allows a p) (hq : P.allows b q) :
    d.unit (P.times hp hq) = d.unit hp * d.unit hq :=
  Units.ext (d.mul (d.allowed _ _ hp) (d.allowed _ _ hq)).2

theorem normal {a : G} {p : Oˣ} (hp : P.allows a p) :
    Normalizes d.algebra.range (d.unit hp) := by
  have h := P.normalizes hp
  constructor
  · rintro _ ⟨x,rfl⟩
    have f := d.mul (d.allowed _ _ hp) (d.coeff _ x.property)
    refine ⟨⟨_,h.forward _ x.property⟩,?_⟩
    exact (d.mul f.1 (d.allowed _ _ (P.inverse hp))).2.trans
      (congrArg (fun x => x * d.read (p⁻¹).val) f.2)
  · rintro _ ⟨x,rfl⟩
    have f := d.mul (d.allowed _ _ (P.inverse hp)) (d.coeff _ x.property)
    refine ⟨⟨_,h.backward _ x.property⟩,?_⟩
    exact (d.mul f.1 (d.allowed _ _ hp)).2.trans
      (congrArg (fun x => x * d.read p.val) f.2)

end Reader

end GI.Auxiliary.SingleExponential.Refinement
