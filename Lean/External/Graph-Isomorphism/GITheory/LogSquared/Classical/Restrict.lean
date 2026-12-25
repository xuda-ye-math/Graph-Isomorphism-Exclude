module

public import GITheory.LogSquared.Classical.Rows

@[expose] public section

/-!
# Passing a rational cell to the next covector stabilizer
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Module Multiplicative

variable {F ι V K : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [Field K] [AddCommGroup V] [Module K V]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]

def coordinate (l : Dual (ZMod p) F) : Dual (ZMod p) (Unit ⊕ ι → F) :=
  l.comp (LinearMap.proj (first ι))

omit [Fintype ι] [DecidableEq ι] in
theorem coordinate_one {l : Dual (ZMod p) F} (hl : l 1 = 1) :
    coordinate (ι := ι) l (fun _ => 1) = 1 := hl

theorem coordinate_block (l : Dual (ZMod p) F) (v : ι → F) (a : SpecialLinearGroup ι F)
    (w : Unit ⊕ ι → F) : coordinate l (block v a • w) = coordinate l w := by
  change l ((block v a).val (first ι) ⬝ᵥ w) = l (w (first ι))
  have he : (block v a).val (first ι) = Pi.single (first ι) 1 := by
    funext j
    cases j with
    | inl j => cases j; simp [block,first]
    | inr j => simp [block,first]
  rw [he,single_dotProduct,one_mul]

namespace Pair
variable (P : Pair (Unit ⊕ ι) F K V) (l : Dual (ZMod p) F)

abbrev nextSpace := cell P.translation (coordinate l)

def onBlock (v : ι → F) (a : SpecialLinearGroup ι F) :
    P.nextSpace l ≃ₗ[K] P.nextSpace l :=
  (P.arrow (block v a) (coordinate_block l v a)).restrict

theorem onBlock_mul (v w : ι → F) (a b : SpecialLinearGroup ι F) :
    P.onBlock l v a * P.onBlock l w b = P.onBlock l (v + a • w) (a*b) := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change (P.linear (block v a) * P.linear (block w b)) x.val = P.linear _ x.val
  rw [← map_mul,block_mul]

def child : Pair ι F K (P.nextSpace l) where
  translation := MonoidHom.mk' (fun v => P.onBlock l v.toAdd 1) (by
    intro v w
    rw [onBlock_mul,one_smul,one_mul]
    rfl)
  linear := MonoidHom.mk' (P.onBlock l 0) (by
    intro a b
    rw [onBlock_mul,smul_zero,zero_add])
  transport a v := by
    change P.onBlock l (a • v) 1 * P.onBlock l 0 a =
      P.onBlock l 0 a * P.onBlock l v 1
    rw [onBlock_mul,onBlock_mul,one_smul,add_zero,zero_add,one_mul,mul_one]

theorem child_image (x : P.nextSpace l) (v : ι → F) (a : SpecialLinearGroup ι F) :
    ((P.child l).images x (v,a)).val = P.linear (block v a) x.val := by
  change ((P.onBlock l v 1 * P.onBlock l 0 a) x).val = _
  rw [onBlock_mul,one_smul,add_zero,one_mul]
  rfl

end Pair
end GI.LogSquared.Classical.Natural
