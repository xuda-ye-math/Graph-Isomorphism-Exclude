module

public import Isomorphism.LogSquared.CircuitRAM.Images
public import GIMachine.Quartic.Affine.Operators.Full
public import GIMachine.Quartic.Solvable.Inspect.Compare
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows
public import GIMachine.First.Cap.Log

@[expose] public section

/-! # Matrices on a finite extension field written in prime-field coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ShortDual

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.LogSquared.StraightLine
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
open scoped _root_.Classical commutatorElement

/-- Matrices may be linear over any extension. For pricing and evaluation
we use only their underlying linear maps over the prime field. -/
structure Display where
  p : ℕ
  [prime : Fact p.Prime]
  F : Type
  [field : Field F]
  [algebra : Algebra (ZMod p) F]
  V : Type
  [add : AddCommGroup V]
  [finite : Finite V]
  [space : Module F V]
  [base : Module (ZMod p) V]
  [tower : IsScalarTower (ZMod p) F V]
  c : Coordinates (ZMod p) V

attribute [instance] Display.prime Display.field Display.algebra Display.add Display.space
  Display.base Display.tower Display.finite

namespace Display

variable (x : Display)

abbrev group := (Module.End x.F x.V)ˣ

def mat (g : x.group) : Module.End (ZMod x.p) x.V := g.val.restrictScalars _

theorem injective : Function.Injective x.mat := by
  intro a b e
  exact Units.ext (LinearMap.ext fun v => DFunLike.congr_fun e v)

theorem product (a b : x.group) : x.mat (a * b) = x.mat a * x.mat b := by
  ext v
  rfl

theorem unit : x.mat 1 = 1 := by
  ext v
  rfl

def encode (g : x.group) := Elimination.row x.c.endomorphisms.tests (x.mat g)

def size := x.p + x.c.gens.length * x.c.tests.length + 2

theorem bound (g : x.group) : (x.encode g).length ≤ x.size^3 := by
  apply Affine.row_bound x.c.endomorphisms
  · unfold size; omega
  · unfold size; omega
  rw [x.c.end_lengths.2]
  unfold size
  omega

def iso (g : x.group) : x.V ≃ₗ[ZMod x.p] x.V where
  toLinearMap := x.mat g
  invFun := x.mat g⁻¹
  left_inv v := by
    change (x.mat g⁻¹ * x.mat g) v = v
    rw [← product,inv_mul_cancel,unit]
    rfl
  right_inv v := by
    change (x.mat g * x.mat g⁻¹) v = v
    rw [← product,mul_inv_cancel,unit]
    rfl

end Display

end GI.LogSquared.ShortDual
end
