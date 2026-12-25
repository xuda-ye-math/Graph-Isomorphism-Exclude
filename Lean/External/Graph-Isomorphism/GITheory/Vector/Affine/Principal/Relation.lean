module

public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.Algebra.Central.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

/-!
# Coefficient ideals of a commuting family

A dependence among centralizing elements with coefficients in a
simple algebra is stable under multiplication on either side. This
allows one coefficient to be normalized to one while retaining all
the prescribed zeros.
-/

namespace GI.Vector.Affine.Slots

open Module

variable {F A B ι : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] [Fintype ι]
    (φ : A →ₐ[F] B) (c : ι → B)

def combine : (ι → A) →ₗ[F] B where
  toFun x := ∑ i, φ (x i) * c i
  map_add' x y := by simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,map_smul,Algebra.smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]

def Supported (s : Finset ι) (x : ι → A) : Prop := combine φ c x = 0 ∧ ∀ j ∉ s, x j = 0

variable {φ c} {s : Finset ι} {x y : ι → A}

theorem Supported.left (h : Supported φ c s x) (a : A) :
    Supported φ c s (fun j => a * x j) := by
  have he := h.1
  change ∑ j, φ (x j) * c j = 0 at he
  refine ⟨?_,fun j hj => by dsimp only; rw [h.2 j hj,mul_zero]⟩
  change ∑ j, φ (a * x j) * c j = 0
  simp only [map_mul,mul_assoc,← Finset.mul_sum,he,mul_zero]

theorem Supported.right (h : Supported φ c s x)
    (hc : ∀ i a, φ a * c i = c i * φ a) (a : A) :
    Supported φ c s (fun j => x j * a) := by
  have he := h.1
  change ∑ j, φ (x j) * c j = 0 at he
  refine ⟨?_,fun j hj => by dsimp only; rw [h.2 j hj,zero_mul]⟩
  change ∑ j, φ (x j * a) * c j = 0
  rw [← zero_mul (φ a),← he,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,mul_assoc,hc,mul_assoc]

theorem Supported.add (h : Supported φ c s x) (k : Supported φ c s y) :
    Supported φ c s (x+y) :=
  ⟨by rw [map_add,h.1,k.1,zero_add],fun j hj => by rw [Pi.add_apply,h.2 j hj,k.2 j hj,zero_add]⟩

theorem Supported.neg (h : Supported φ c s x) : Supported φ c s (-x) :=
  ⟨by rw [map_neg,h.1,neg_zero],fun j hj => by rw [Pi.neg_apply,h.2 j hj,neg_zero]⟩

theorem normalized [IsSimpleRing A] (hc : ∀ i a, φ a * c i = c i * φ a)
    (h : Supported φ c s x) {i : ι} (hi : x i ≠ 0) :
    ∃ z, Supported φ c s z ∧ z i = 1 := by
  let U : Set A := {v | ∃ z, Supported φ c s z ∧ z i = v}
  let I := TwoSidedIdeal.mk' U
    ⟨0,⟨map_zero _,fun _ _ => rfl⟩,rfl⟩
    (by rintro a b ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩; exact ⟨_,hv.add hw,rfl⟩)
    (by rintro a ⟨v,hv,rfl⟩; exact ⟨_,hv.neg,rfl⟩)
    (by rintro a b ⟨v,hv,rfl⟩; exact ⟨_,hv.left a,rfl⟩)
    (by rintro a b ⟨v,hv,rfl⟩; exact ⟨_,hv.right hc b,rfl⟩)
  have hm (a : A) : a ∈ I ↔ a ∈ U := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have hx := (hm _).mpr (show x i ∈ U from ⟨x,h,rfl⟩)
  rcases eq_bot_or_eq_top I with hi'|hi'
  · rw [hi',TwoSidedIdeal.mem_bot] at hx
    exact (hi hx).elim
  · exact (hm 1).mp (hi'.symm ▸ TwoSidedIdeal.mem_top A)

end GI.Vector.Affine.Slots
