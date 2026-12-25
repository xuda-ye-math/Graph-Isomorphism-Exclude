module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.FourthMap

@[expose] public section

/-!
# Intertwining after taking the fourth power

Conjugation in the source may be tested after applying the faithful
embedding. The same fact holds on the fourth tensor power. The
calculation is bilinear, so decomposable operators suffice.
-/

namespace GI.Vector.Affine.Frame.FourthPower

open Module TensorProduct
open scoped TensorProduct

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]

def squareOp (a : End F V) := TensorProduct.map a a

omit [FiniteDimensional F V] in
theorem square_mul (a b c : End F V) :
    squareOp a * TensorProduct.map b c = TensorProduct.map (a * b) (a * c) :=
  (TensorProduct.map_comp _ _ _ _).symm

omit [FiniteDimensional F V] in
theorem mul_square (a b c : End F V) :
    TensorProduct.map b c * squareOp a = TensorProduct.map (b * a) (c * a) :=
  (TensorProduct.map_comp _ _ _ _).symm

omit [FiniteDimensional F V] in
theorem square_cancel {a b : End F V} (h : a * b = 1) :
    squareOp a * squareOp b = 1 := by
  change squareOp a * TensorProduct.map b b = _
  rw [square_mul,h]
  exact TensorProduct.map_id

variable (f : End F V →ₐ[F] End F W)
  {a b : End F V} {c d : End F W}
  (h : ∀ t, f (a * t * b) = c * f t * d)

include h in
theorem double_conj (t : End F (V ⊗[F] V)) :
    doubleMap f (squareOp a * t * squareOp b) =
      squareOp c * doubleMap f t * squareOp d := by
  obtain ⟨z,rfl⟩ := pairEquiv.surjective t
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,mul_add,add_mul,map_add,hx,hy,map_add,mul_add,add_mul]
  | tmul x y =>
    rw [pair_apply,square_mul,mul_square,double_apply,h,h,double_apply,square_mul,mul_square]

def fourOp (u : End F V) : End F (Space F V) := squareOp (squareOp u)

include h in
theorem fourth_test (hf : Function.Injective f)
    (hab : a * b = 1) (hba : b * a = 1) (hcd : c * d = 1) (hdc : d * c = 1)
    (t s : End F (Space F V)) :
    fourOp c * onFourth f t = onFourth f s * fourOp c ↔
      fourOp a * t = s * fourOp a := by
  have he : onFourth f (fourOp a * t * fourOp b) =
      fourOp c * onFourth f t * fourOp d :=
    double_conj (doubleMap f) (double_conj f h) t
  have hc : fourOp c * fourOp d = 1 := square_cancel (square_cancel hcd)
  have hd : fourOp d * fourOp c = 1 := square_cancel (square_cancel hdc)
  have ha : fourOp a * fourOp b = 1 := square_cancel (square_cancel hab)
  have hb : fourOp b * fourOp a = 1 := square_cancel (square_cancel hba)
  constructor
  · intro h'
    have hw : fourOp a * t * fourOp b = s := by
      apply onFourth_injective f hf
      rw [he,h',mul_assoc,hc,mul_one]
    rw [← hw,mul_assoc _ (fourOp b),hb,mul_one]
  · intro h'
    rw [h',mul_assoc,ha,mul_one] at he
    rw [he,mul_assoc _ (fourOp d),hd,mul_one]

end GI.Vector.Affine.Frame.FourthPower
