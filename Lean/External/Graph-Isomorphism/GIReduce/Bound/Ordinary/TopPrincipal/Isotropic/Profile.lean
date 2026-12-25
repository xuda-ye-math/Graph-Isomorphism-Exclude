module

public import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Tensor
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Two orthogonal isotropic exponent vectors

The first two coordinates form the identity matrix. The last two
coordinates come from a representation of minus one as a sum of
squares modulo the prime. We use natural representatives for all
four exponents, including the negative coefficient.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.Vector.Affine.Frame
open scoped TensorProduct

structure Profile where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

namespace Profile

def dot (u v : Profile) : ℕ := (u.a*v.a + u.b*v.b) + (u.c*v.c + u.d*v.d)

theorem plane (r : ℕ) [Fact r.Prime] :
    ∃ u v : Profile, u.a = 1 ∧ u.b = 0 ∧ v.a = 0 ∧ v.b = 1 ∧
      r ∣ u.dot u ∧ r ∣ v.dot v ∧ r ∣ u.dot v := by
  obtain ⟨x,y,h⟩ := ZMod.sq_add_sq r (-1)
  refine ⟨⟨1,0,x.val,(-y).val⟩, ⟨0,1,y.val,x.val⟩, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [dot, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_zero, ZMod.natCast_zmod_val]
  · linear_combination h
  · linear_combination h
  · ring

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def op (u : Profile) (A : End F V) : End F (FourthPower.Space F V) :=
  TensorProduct.map (TensorProduct.map (A ^ u.a) (A ^ u.b))
    (TensorProduct.map (A ^ u.c) (A ^ u.d))

theorem op_pow (u : Profile) {A : End F V} {m : ℕ} (h : A ^ m = 1) :
    u.op A ^ m = 1 := by
  have he (k : ℕ) : (A ^ k) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]
  simp only [op, TensorProduct.map_pow, he, TensorProduct.map_one]

end Profile
end GI.Vector.Coordinates.Isotropic
