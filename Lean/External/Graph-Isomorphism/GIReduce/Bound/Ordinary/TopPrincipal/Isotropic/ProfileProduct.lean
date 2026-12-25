module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Intertwine

@[expose] public section

/-!
# Multiplication of projective profiles

The exponent profile sends a projective product to a projective
product whenever the two original factors commute up to a unit.
The fourth tensor product retains all four scalar factors.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.Vector.Affine.Frame
open scoped TensorProduct

namespace Profile

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def weight (w : Profile) := (w.a+w.b)+(w.c+w.d)

theorem op_power (w : Profile) (A : End K V) (k : ℕ) :
    w.op A ^ k = w.op (A ^ k) := by
  simp only [op,TensorProduct.map_pow,← pow_mul]
  rw [Nat.mul_comm k w.a,Nat.mul_comm k w.b,Nat.mul_comm k w.c,Nat.mul_comm k w.d]

theorem op_scalar (w : Profile) (c : K) :
    w.op (c • (1 : End K V)) =
    c ^ w.weight • (1 : End K (FourthPower.Space K V)) := by
  simp only [op,weight,smul_pow,one_pow,TensorProduct.map_smul_left,
    TensorProduct.map_smul_right,TensorProduct.map_one,← mul_smul,pow_add]
  ring_nf

theorem op_scalar_power (w : Profile) {A : End K V} {k : ℕ} {c : K}
    (h : A ^ k = c • (1 : End K V)) :
    w.op A ^ k = c ^ w.weight • (1 : End K (FourthPower.Space K V)) := by
  rw [op_power,h,op_scalar]

variable {A B C : End K V} {c : K} {u : Kˣ}

theorem product_power (h : Rel A B A c) (hc : c ≠ 0)
    (hu : A * B = (u : K) • C) (k : ℕ) :
    ∃ e : Kˣ, A ^ k * B ^ k = (e : K) • C ^ k := by
  induction k with
  | zero => exact ⟨1,by rw [pow_zero,pow_zero,pow_zero,one_mul,Units.val_one,one_smul]⟩
  | succ k ih =>
    obtain ⟨e,he⟩ := ih
    have hm := h.both 1 k
    rw [one_mul,pow_one] at hm
    unfold Rel at hm
    refine ⟨Units.mk0 _ hc ^ k * (e*u),?_⟩
    rw [pow_succ,pow_succ,pow_succ,mul_assoc,← mul_assoc A,hm,smul_mul_assoc,mul_smul_comm,
      ← mul_assoc,← mul_assoc,he,smul_mul_assoc,smul_mul_assoc,mul_assoc,hu,mul_smul_comm,
      Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_mk0,
      mul_smul,mul_smul]

theorem op_product (w : Profile) (h : Rel A B A c) (hc : c ≠ 0)
    (hu : A * B = (u : K) • C) :
    ∃ e : Kˣ, w.op A * w.op B = (e : K) • w.op C := by
  obtain ⟨a,ha⟩ := product_power h hc hu w.a
  obtain ⟨b,hb⟩ := product_power h hc hu w.b
  obtain ⟨d,hd⟩ := product_power h hc hu w.c
  obtain ⟨e,he⟩ := product_power h hc hu w.d
  refine ⟨(a*b)*(d*e),?_⟩
  simp only [op,← TensorProduct.map_mul,ha,hb,hd,he,TensorProduct.map_smul_left,
    TensorProduct.map_smul_right,← mul_smul,Units.val_mul]
  ring_nf

end Profile

end GI.Vector.Coordinates.Isotropic

