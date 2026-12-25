module

public import GITheory.Group.Height.Outer.PSU.Matrix.Block
public import GITheory.Group.Height.Outer.PSU.Recognize.Generation
public import GITheory.Group.Height.Outer.PSU.Quotient.Representation

@[expose] public section

/-!
# Commutators of the middle isometries

The commutator of two middle isometries has determinant one. It extends
to an element of the special unitary cover that fixes the Weyl element.
Agreement on the translations and on this element proves equality of
automorphisms of the projective quotient.
-/

namespace GI.Height.OuterBudget.Unitary

open GI.Simple
open scoped commutatorElement

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    {q : SU ι F →* T} {a b : MulAut T}
    {g f : (ι → F) ≃ₗ[F] (ι → F)}

theorem ActsBy.mul (ha : ActsBy q a g) (hb : ActsBy q b f) : ActsBy q (a*b) (g*f) := by
  constructor
  · intro x y
    rw [mul_apply_eq_comp,mul_apply_eq_comp,ha.1,hb.1]
  intro x z h
  obtain ⟨k,hb'⟩ := hb.2 x z h
  obtain ⟨l,ha'⟩ := ha.2 _ _ k
  exact ⟨l,(congrArg a hb').trans ha'⟩

theorem ActsBy.inner [IsSimpleGroup T] (ha : ActsBy q a g) (hb : ActsBy q b f)
    (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (SU ι F))
    {u δ : F} (hu : star u ≠ u) (hd : δ ≠ 0) (hs : star δ = -δ)
    (hwa : a (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs))
    (hwb : b (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs)) :
    ⁅a,b⁆ ∈ inner T := by
  obtain ⟨s,ht,hw⟩ := isometry_commutator g f ha.1 hb.1
  have he (x : ι → F) : ⁅g,f⁆ ((f*g) x) = (g*f) x := by
    rw [← mul_apply_eq_comp,commutatorElement_def,mul_assoc (g*f) g⁻¹ f⁻¹,
      ← mul_inv_rev,inv_mul_cancel_right]
  refine ⟨q s,?_⟩
  rw [commutatorElement_def,mul_assoc,← mul_inv_rev,eq_mul_inv_iff_mul_eq]
  apply aut_ext q hq hk hu hd hs
  · intro x z hx
    obtain ⟨k,hk'⟩ := (hb.mul ha).2 x z hx
    obtain ⟨l,hl⟩ := (ha.mul hb).2 x z hx
    have h' : Admissible (⁅g,f⁆ ((f*g) x)) z := by rw [he]; exact l
    rw [MulAut.mul_apply,hk',MulAut.conj_apply,← map_inv,← map_mul,← map_mul,
      ht _ _ k h',hl]
    exact congrArg q (shift_eq_iff.mpr ⟨he x,rfl⟩)
  rw [MulAut.mul_apply,MulAut.mul_apply,MulAut.mul_apply,hwa,hwb,hwa,MulAut.conj_apply,
    ← map_inv,← map_mul,← map_mul,hw]

end GI.Height.OuterBudget.Unitary
