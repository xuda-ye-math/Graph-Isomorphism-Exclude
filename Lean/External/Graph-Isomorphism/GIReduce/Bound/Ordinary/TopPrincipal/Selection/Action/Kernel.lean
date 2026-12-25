module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Motion
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Stabilizer

@[expose] public section

/-!
# Kernel of the local automorphism action

The selected quotient is perfect. A normalizer acting trivially on
that quotient commutes with the lifted operators already before
extension of scalars. It therefore fixes the full embedded matrix
algebra on the chosen slot.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module TensorProduct

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}

theorem SelectedSlot.perfect_image (s : SelectedSlot N) :
    Group.IsPerfect (s.U.map N.action.adjoint.left) := by
  let q := N.action.adjoint.left.subgroupMap s.U
  have hk : s.π.ker = q.ker := by
    ext u
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, s.kernel, Subtype.ext_iff]
    rfl
  let e := (QuotientGroup.quotientKerEquivOfSurjective _ s.onto).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective q (N.action.adjoint.left.subgroupMap_surjective _)))
  exact Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective

namespace Selection

variable (z : Selection B) (i : z.family.I) (g : z.slotStabilizer i)
    (hg : z.localAut i g = 1)

include hg in
theorem local_commutes (u : z.family.U i) :
    N.action.left g.val * N.action.left u.val = N.action.left u.val * N.action.left g.val := by
  have := (z.family.slot i).perfect_image
  apply Slots.perfect_commutes N.action.left N.action.adjoint.left (z.family.U i) g.val
    (fun y hy => (N.action.central_iff y).mp hy) _ _ u.property
  intro v hv
  have h : N.action.adjoint.left (g.val*v*g.val⁻¹*v⁻¹) = 1 :=
    (z.localAut_iff i g).mp hg ⟨v,hv⟩
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at h
  exact mul_inv_eq_iff_eq_mul.mp h

include hg in
theorem local_fixed (E : Type) [Field E] [Algebra N.powerBase.K E] (u : z.family.U i) :
    let D := FourthPower.change E N.powerBase.representation
    D.onEnd.act g.val (D.act u.val) = D.act u.val := by
  intro D
  rw [D.onEnd_act]
  have h : N.action.left (g.val⁻¹*u.val*g.val) = N.action.left u.val := by
    rw [map_mul, map_mul, map_inv, mul_assoc, ← z.local_commutes i g hg u, inv_mul_cancel_left]
  have he : N.powerBase.representation.act (g.val⁻¹*u.val*g.val) =
      N.powerBase.representation.act u.val := by
    have h' := congrArg Inv.inv h
    rw [← map_inv, ← map_inv] at h'
    exact LinearMap.ext fun v => by
      simpa only [LinearRight.left_apply, inv_inv, PowerBase.act] using DFunLike.congr_fun h' v
  exact congrArg (fun t => LinearMap.baseChange E t) he

namespace Presentation

variable {z} {E : Type} [Field E] [Algebra N.powerBase.K E] (S : z.Presentation E)

include hg in
theorem fixes_matrix (A : End E (S.V i)) :
    (FourthPower.change E N.powerBase.representation).onEnd.act g.val (S.f i A) = S.f i A := by
  let D := FourthPower.change E N.powerBase.representation
  have hm : S.f i A ∈ (S.f i).range := ⟨A, rfl⟩
  rw [S.hr] at hm
  let φ := LinearEquiv.conjAlgEquiv E (D.equiv g.val)
  change φ (S.f i A) = S.f i A
  generalize S.f i A = M at hm ⊢
  induction hm using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨u, rfl⟩ := h; exact z.local_fixed i g hg E u
  | algebraMap c => exact φ.commutes c
  | add _ _ _ _ hu hv => rw [map_add, hu, hv]
  | mul _ _ _ _ hu hv => rw [map_mul, hu, hv]

end Presentation
end Selection
end GI.Vector.Affine.Frame
