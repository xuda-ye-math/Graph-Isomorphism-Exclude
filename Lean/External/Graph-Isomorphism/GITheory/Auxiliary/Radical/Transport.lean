module

public import GITheory.Auxiliary.Radical.Linear

@[expose] public section

/-!
# Equivariance of the two coefficient actions

Multiplication on the left changes by conjugation with B and on the
right by conjugation with P. The two conjugations coincide modulo
the radical, so the action on both coefficients is the same.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

variable (g h : L.motions)

theorem raw_pre (a : M) (x : L.U) :
    L.raw g (L.pre a x) = L.pre (((L.B g)⁻¹).val*a*(L.B g).val) (L.raw g x) := by
  apply Subtype.ext
  simp only [raw_val,pre_val,mul_assoc,Units.mul_inv_cancel_left]

theorem raw_post (a : M) (x : L.U) :
    L.raw g (L.post a x) = L.post (((L.P g)⁻¹).val*a*(L.P g).val) (L.raw g x) := by
  apply Subtype.ext
  simp only [raw_val,post_val,mul_assoc,Units.mul_inv_cancel_left]

theorem act_left (r : L.matched) (x : L.V) :
    L.act g (L.onLeft r x) = L.onLeft (L.conjugate g r) (L.act g x) := by
  obtain ⟨y,rfl⟩ := L.repr x
  rw [onLeft_cls,act_cls,act_cls,onLeft_cls,raw_pre]
  apply L.pre_eq
  change bar F _ = bar F (((L.P g)⁻¹).val * r.val.1 * (L.P g).val)
  simp only [map_mul,L.project (L.agree_inv g),L.project (L.agree g)]

theorem act_right (r : L.matched) (x : L.V) :
    L.act g (L.onRight r x) = L.onRight (L.conjugate g r) (L.act g x) := by
  obtain ⟨y,rfl⟩ := L.repr x
  rw [onRight_cls,act_cls,act_cls,onRight_cls,raw_post]
  apply L.post_eq
  change bar F _ = bar F (((L.B g)⁻¹).val * r.val.2 * (L.B g).val)
  simp only [map_mul,L.project (L.agree_inv g),L.project (L.agree g)]

theorem act_linear (r : L.matched) (x : L.V) :
    L.act g (L.linear x r) = L.linear (L.act g x) (L.conjugate g r) :=
  (map_sub (L.act g) (L.onLeft r x) (L.onRight r x)).trans
    (congrArg₂ (· - ·) (L.act_left g r x) (L.act_right g r x))

def shifted (w : L.V) := L.act g w + L.offset g - w

theorem shifted_mul (w : L.V) :
    L.shifted (g*h) w = L.act h (L.shifted g w) + L.shifted h w := by
  simp only [shifted,act_mul,offset_mul,map_sub,map_add]
  abel

theorem shifted_one (w : L.V) : L.shifted 1 w = 0 := by
  rw [shifted,act_one,offset_one,add_zero,sub_self]

theorem central {w : L.V} (hw : L.linear w = L.delta) (r : L.matched) :
    L.linear (L.shifted g w) r = 0 := by
  let t := L.conjugate g⁻¹ r
  have he : L.conjugate g t = r := L.conjugate_back _ r
  have ht := L.act_linear g t w
  rw [he,hw] at ht
  have hu := L.conjugate_delta g t
  rw [he,ht] at hu
  rw [shifted,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,hw,← hu,sub_self]

end Layer

end GI.Auxiliary.Radical
