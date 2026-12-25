module

public import GITheory.Auxiliary.SingleExponential.Operators.Solutions

@[expose] public section

/-!
# Reading coefficients at the identity coordinate

The coefficient in the image algebra can be recovered by evaluating
one operator on the source. With no omitted subgroup the one-sided
test is exact, including its algebra of singular intertwiners.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection GI.Auxiliary.Common

namespace Anchor

variable {x y : V} (hx : P.read x = 1) (hy : P.read y = 1)

include hx in
theorem post_injective : Function.Injective P.post := by
  intro a b e
  have h := congrArg (fun f : RowEnd K V => P.read (f.unop x)) e
  simpa only [P.read_post,hx,one_mul] using h

def postUnits (hx : P.read x = 1) : Cˣ ≃* P.post.rangeˣ :=
  Units.mapEquiv (AlgEquiv.ofBijective P.post.rangeRestrict
    ⟨fun _ _ e => P.post_injective hx (congrArg Subtype.val e),P.post.rangeRestrict_surjective⟩).toMulEquiv

theorem recover (u : P.post.rangeˣ) :
    ((P.postUnits hx).symm u).val = P.read (push x (extend u)) := by
  obtain ⟨s,rfl⟩ := (P.postUnits hx).surjective u
  rw [MulEquiv.symm_apply_apply]
  change s.val = P.read (P.right x s.val)
  rw [P.read_right,hx,one_mul]

def bare : Probe P where
  E := P.pre.range
  left a := ⟨a,rfl⟩
  commute a _ hb := by obtain ⟨b,rfl⟩ := hb; exact P.cross a b
  stable g _ _ h := by
    obtain ⟨_,⟨b,rfl⟩,rfl⟩ := mem.mp h
    exact mem.mpr ⟨_,⟨op (B.γ g⁻¹ b.unop),rfl⟩,(P.move_pre g b.unop _).symm⟩

include hx in
theorem bare_algebra : P.bare.algebra x = P.centralizer x := by
  refine le_antisymm ?_ (P.bare.contains x)
  intro a ha
  obtain ⟨_,⟨b,rfl⟩,e⟩ := mem.mp ((P.bare.mem_algebra _).mp ha)
  change P.left x b.unop = P.right x a at e
  have h := congrArg P.read e
  rw [P.read_left,P.read_right,hx,mul_one,one_mul] at h
  rw [h] at e
  exact e.symm

include hx hy in
theorem bare_exact [Finite C] [Module.Finite K V] (g : G) (s : Cˣ) :
    P.bare.question.test x y g s ↔ P.move g s x = y := by
  refine ⟨fun h => ?_,P.bare.question.retain⟩
  obtain ⟨u,hu⟩ := (P.bare.units x y g s).mp h
  have hf : P.flip.read x = 1 := congrArg op hx
  obtain ⟨v,rfl⟩ := (P.flip.postUnits hf).surjective u
  change P.left (P.byRight g s x) v.val.unop = y at hu
  have he : P.ρ.act g (P.left (P.right x s.val) (B.send g (back v)).val) = y := by
    rw [P.act_left,Coefficients.send_val,← RingAut.mul_apply,← map_mul B.γ,inv_mul_cancel,map_one]
    exact hu
  rw [P.forced hx hy he] at he
  exact he

end Anchor
end GI.Auxiliary.SingleExponential.Operators
