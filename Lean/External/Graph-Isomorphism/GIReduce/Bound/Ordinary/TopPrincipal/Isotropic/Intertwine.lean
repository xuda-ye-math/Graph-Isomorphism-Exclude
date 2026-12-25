module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Profile

@[expose] public section

/-!
# Scalar intertwining and tensor powers

A scalar commutator in the original space contributes its power
by the dot product of the two exponent vectors in the tensor space.
This also records the corresponding normalization by a diagonal
operator on all four factors.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.Vector.Affine.Frame
open scoped TensorProduct

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def Rel (A S B : End F V) (c : F) : Prop := A * S = c • (S * B)

namespace Rel

variable {A S B P Q : End F V} {c d : F}

theorem mul (h : Rel A S B c) (k : Rel P S Q d) : Rel (A*P) S (B*Q) (c*d) := by
  unfold Rel at *
  rw [mul_assoc, k, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, mul_assoc,
    ← mul_smul, mul_comm d c]

theorem pow (h : Rel A S B c) (m : ℕ) : Rel (A^m) S (B^m) (c^m) := by
  induction m with
  | zero => simp [Rel]
  | succ m ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact ih.mul h

theorem both (h : Rel A S A c) (m n : ℕ) : Rel (A^m) (S^n) (A^m) (c^(m*n)) := by
  rw [pow_mul]
  induction n with
  | zero => simp [Rel]
  | succ n ih =>
    have he := h.pow m
    unfold Rel at *
    rw [pow_succ, pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, he,
      mul_smul_comm, mul_smul, mul_assoc]

theorem pair (h : Rel A S B c) {R : End F V} (k : Rel P R Q d) :
    Rel (TensorProduct.map A P) (TensorProduct.map S R) (TensorProduct.map B Q) (c*d) := by
  unfold Rel at *
  rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, h, k,
    TensorProduct.map_smul_left, TensorProduct.map_smul_right, mul_smul]

theorem powers (h : Rel A S A c) (u v : Profile) :
    Rel (u.op A) (v.op S) (u.op A) (c ^ u.dot v) := by
  simp only [Profile.dot, pow_add]
  exact ((h.both u.a v.a).pair (h.both u.b v.b)).pair
    ((h.both u.c v.c).pair (h.both u.d v.d))

theorem diagonal (h : Rel A S B c) (u : Profile) :
    ∃ d : F, Rel (u.op A)
      (TensorProduct.map (TensorProduct.map S S) (TensorProduct.map S S)) (u.op B) d :=
  ⟨_, ((h.pow u.a).pair (h.pow u.b)).pair ((h.pow u.c).pair (h.pow u.d))⟩

theorem root {r : ℕ} (h : Rel A S A c) (hS : S ≠ 0)
    (ha : ∃ a : Fˣ, A^r = (a : F) • (1 : End F V)) : c^r = 1 := by
  obtain ⟨a, ha⟩ := ha
  have e := h.pow r
  unfold Rel at e
  rw [ha, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at e
  exact smul_left_injective F (smul_ne_zero a.ne_zero hS) (e.symm.trans (one_smul F _).symm)

theorem isotropic {r : ℕ} (h : Rel A S A c) {u v : Profile} (hd : r ∣ u.dot v)
    (hS : S ≠ 0) (ha : ∃ a : Fˣ, A^r = (a : F) • (1 : End F V)) :
    Commute (u.op A) (v.op S) := by
  obtain ⟨m, hm⟩ := hd
  have e := h.powers u v
  unfold Rel at e
  rw [hm, pow_mul, h.root hS ha, one_pow, one_smul] at e
  exact e

end Rel
end GI.Vector.Coordinates.Isotropic
