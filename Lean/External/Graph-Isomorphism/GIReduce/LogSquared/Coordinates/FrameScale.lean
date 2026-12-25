module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Columns

@[expose] public section

/-! # Local frame scalars cancel in the complete tensor operator -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open GI.Vector.Coordinates Module PiTensorProduct
open scoped TensorProduct

variable {F X H : Type} [Field F] [Group H] {W : X → Type}
    [∀ x, AddCommGroup (W x)] [∀ x, Module F (W x)]
    (M : TensorMotion F W H) (a : X → Fˣ)

def ratio (g : H) (x : X) : Fˣ := a (M.π g x) / a x

theorem idle (g : H) (x : X) (h : M.π g x = x) : ratio M a g x = 1 := by
  rw [ratio,h,div_self']

theorem chain (g k : H) (x : X) :
    ratio M a (g*k) x = ratio M a g (M.π k x) * ratio M a k x := by
  simp only [ratio,map_mul,Equiv.Perm.mul_apply,div_mul_div_cancel]

def motion : TensorMotion F W H where
  π := M.π
  lift g x := (M.lift g x).trans (LinearEquiv.smulOfUnit (ratio M a g x))
  one x v := by
    change (ratio M a 1 x : F) • M.move 1 v x = _
    rw [idle M a 1 x (by rw [map_one];rfl), Units.val_one, one_smul]
    exact M.one x v
  mul g k x := by
    obtain ⟨c,hc⟩ := M.mul g k x
    refine ⟨c,fun v => ?_⟩
    change (ratio M a (g*k) x : F) • M.lift (g*k) x _ =
      (c : F) • ((ratio M a k x : F) • M.lift k x
        ((ratio M a g (M.π k x) : F) • M.lift g (M.π k x) _))
    rw [hc v,chain,Units.val_mul,map_smul,mul_smul,smul_comm _ (c : F),
      smul_comm _ (c : F),smul_comm (ratio M a g _ : F) (ratio M a k _ : F)]

theorem local_entry {κ : X → Type} (B : ∀ x, Basis (κ x) F (W x))
    (g : H) (x : X) (r : κ x) (s : κ (M.π g x)) :
    (motion M a).localMatrix B g x r s =
      (ratio M a g x : F) * M.localMatrix B g x r s := by
  change (B x).repr ((ratio M a g x : F) • M.lift g x (B _ s)) r = _
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
  rfl

variable [Fintype X]

theorem total (g : H) : ∏ x, ratio M a g x = 1 := by
  unfold ratio
  rw [Finset.prod_div_distrib, Equiv.prod_comp (M.π g) a, div_self']

theorem exact_operator (g : H) (z : ⨂[F] x, W x) :
    (motion M a).operator g z = M.operator g z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    have h : (motion M a).move g v = fun x => (ratio M a g x : F) • M.move g v x := rfl
    rw [map_smul,map_smul,TensorMotion.pure,TensorMotion.pure,h,
      MultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply,← Units.coe_prod,total,Units.val_one,one_smul]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

end GI.LogSquared.Coordinates.FrameScale
end
