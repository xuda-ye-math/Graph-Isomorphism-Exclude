module

public import GIReduce.Algebra.Finite.Nonunit.Inspect

@[expose] public section

/-!
# A field structure with linear-equation inversion

The inverse of a field element is taken from a specified elimination.
No arbitrary inverse chosen from the existence theorem is used.
-/

namespace GI.FiniteAlgebra.Nonunit

open Module

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra (ZMod p) A]
  (d : Coordinates (ZMod p) A) (h : IsField A)

def reciprocal (x : A) := (d.solve d (LinearMap.mulLeft (ZMod p) x) 1).getD 0

include h in
theorem reciprocal_zero : reciprocal d 0 = 0 := by
  have := h.nontrivial
  unfold reciprocal
  cases he : d.solve d (LinearMap.mulLeft (ZMod p) 0) 1 with
  | none => rfl
  | some x =>
    have hx : 0 * x = 1 := d.solve_some d _ _ he
    rw [zero_mul] at hx
    exact (zero_ne_one hx).elim

include h in
theorem reciprocal_spec (x : A) (hx : x ≠ 0) : x * reciprocal d x = 1 :=
  d.solve_getD d (LinearMap.mulLeft (ZMod p) x) 1 (h.mul_inv_cancel hx)

@[instance_reducible] def fieldStructure : Field A where
  __ := (‹CommRing A› :)
  __ := h
  inv := reciprocal d
  inv_zero := reciprocal_zero d h
  mul_inv_cancel := reciprocal_spec d h
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

theorem full_field {B : Type*} [Ring B] [Nontrivial B] (φ : A →+* B)
    (hs : Function.Surjective φ) (ha : IsField A) : IsField B := by
  refine ⟨exists_pair_ne _,?_,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := hs x
    obtain ⟨v,rfl⟩ := hs y
    rw [← map_mul,← map_mul,mul_comm]
  · intro x hx
    obtain ⟨u,rfl⟩ := hs x
    have hu : u ≠ 0 := fun h0 => hx (h0.symm ▸ map_zero φ)
    obtain ⟨v,hv⟩ := ha.mul_inv_cancel hu
    exact ⟨φ v,by rw [← map_mul,hv,map_one]⟩

end GI.FiniteAlgebra.Nonunit
