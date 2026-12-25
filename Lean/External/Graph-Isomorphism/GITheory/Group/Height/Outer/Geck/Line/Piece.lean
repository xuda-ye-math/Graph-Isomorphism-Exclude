module

public import GITheory.Group.Height.Outer.Geck.Line.Generator
public import GITheory.Group.Height.Outer.Geck.Exponential.Conjugate

@[expose] public section

/-!
# Reading a single homogeneous component

The coordinate readout uses only entries in one degree of the matrix
minus the identity. In characteristic zero its value is the scalar
multiplying the corresponding root generator whenever that component
belongs to the adjoint algebra.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    {k : Type*} [Field k] {s : Specialization K k}
    [Fintype ι] [P.IsReduced] {j : ι}

namespace Frame

variable (C : Frame b K j)

theorem read_piece (x : Rep b K) : C.read x =
    (matrix C.g.val⁻¹ * piece (P.root j) (matrix x - 1) * matrix C.g.val : Mat b K)
      (.inl C.i) (.inr (source C.i (!C.minus))) := by
  have hw : (weylHom b K C.g)⁻¹ • P.root j = P.root (source C.i C.minus) := by
    apply inv_smul_eq_iff.mpr
    rw [P.weylGroup_apply_root,C.hit]
  have hp := (moves_of_mem C.g).inv.piece_conj (P.root j) (matrix x - 1)
  rw [inv_inv,hw,mul_sub,mul_one,sub_mul,← matrix_mul C.g.val⁻¹ C.g.val,
    inv_mul_cancel,matrix_one,← matrix_mul,← matrix_mul] at hp
  rw [← hp,piece_apply,ite_eq_left]
  · rfl
  rw [weight_inl,weight_inr,zero_sub]
  cases C.minus <;> simp [source]

theorem read_eq {x y : Rep b K}
    (h : piece (P.root j) (matrix x - 1) = piece (P.root j) (matrix y - 1)) :
    C.read x = C.read y := by
  rw [C.read_piece x,C.read_piece y,h]

theorem read_zero {x : Rep b K} (h : piece (P.root j) (matrix x - 1) = 0) : C.read x = 0 := by
  rw [read_piece,h,mul_zero,zero_mul,Matrix.zero_apply]

theorem read_scalar {x : Rep b K} {c : K}
    (h : piece (P.root j) (matrix x - 1) = c • C.generator) : C.read x = c := by
  rw [read_piece,h,Matrix.mul_smul,Matrix.smul_mul,generator_back,
    Matrix.smul_apply,simpleGenerator_pivot,smul_eq_mul,mul_one]

theorem leading [CharZero K] {x : Rep b K}
    (hx : piece (P.root j) (matrix x - 1) ∈ adjoint b K) :
    piece (P.root j) (matrix x - 1) = C.read x • C.generator := by
  obtain ⟨c,hc⟩ := adjoint_line j C.generator_mem C.generator_degree C.generator_ne
    hx (piece_homogeneous _ _)
  rw [C.read_scalar hc,hc]

end Frame
end GI.Geck.Bruhat
