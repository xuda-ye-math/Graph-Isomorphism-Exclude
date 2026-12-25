module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Factors

@[expose] public section

/-!
# Stabilizer action on a selected simple quotient

An element fixing the slot normalizes the lift and its scalar kernel.
The quotient map is surjective, so the multiplication law on the lift
determines the multiplication law on simple automorphisms.
-/

noncomputable section
namespace GI.Vector.Affine.Frame.Selection

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {B : N.Packing K a R} (z : Selection B) (i : z.family.I)

abbrev slotStabilizer : Subgroup N.G := (RightAction.ofPerm z.π).stabilizer i

theorem mem_slotStabilizer (g : N.G) : g ∈ z.slotStabilizer i ↔ z.π g i = i := by
  change (z.π g)⁻¹ i = i ↔ _
  exact (Equiv.symm_apply_eq (z.π g)).trans eq_comm

theorem slot_fixed (g : z.slotStabilizer i) : z.π g.val i = i :=
  (z.mem_slotStabilizer i g.val).mp g.property

theorem normalize_slot (g : z.slotStabilizer i) :
    z.family.U i = (z.family.U i).map (MulAut.conj g.val).toMonoidHom := by
  have he := z.U_π g.val i
  rwa [z.slot_fixed i g] at he

def localLift (g : z.slotStabilizer i) : MulAut (z.family.U i) :=
  (z.family.slot i).carrierEquiv _ g.val (z.normalize_slot i g)

theorem localLift_val (g : z.slotStabilizer i) (u : z.family.U i) :
    (z.localLift i g u).val = g.val * u.val * g.val⁻¹ := rfl

def onFactor (g : z.slotStabilizer i) : MulAut (z.family.T i) :=
  (z.family.slot i).quotientEquiv _ g.val (z.normalize_slot i g)

private theorem onFactor_apply (g : z.slotStabilizer i) (u : z.family.U i) :
    z.onFactor i g ((z.family.slot i).π u) = (z.family.slot i).π (z.localLift i g u) :=
  (z.family.slot i).quotientEquiv_apply _ g.val (z.normalize_slot i g) u

def localAut : z.slotStabilizer i →* MulAut (z.family.T i) :=
  MonoidHom.mk' (z.onFactor i) (by
    intro g h
    apply MulEquiv.ext
    intro t
    obtain ⟨u,rfl⟩ := (z.family.slot i).onto t
    rw [MulAut.mul_apply,onFactor_apply,onFactor_apply,onFactor_apply]
    apply congrArg (z.family.slot i).π
    apply Subtype.ext
    simp only [localLift_val,Subgroup.coe_mul,mul_inv_rev,mul_assoc])

theorem localAut_apply (g : z.slotStabilizer i) (u : z.family.U i) :
    z.localAut i g ((z.family.slot i).π u) = (z.family.slot i).π (z.localLift i g u) :=
  z.onFactor_apply i g u

theorem localAut_iff (g : z.slotStabilizer i) :
    z.localAut i g = 1 ↔
      ∀ u : z.family.U i, g.val * u.val * g.val⁻¹ * u.val⁻¹ ∈ N.Scalars := by
  have he (u : z.family.U i) : z.localAut i g ((z.family.slot i).π u) =
      (z.family.slot i).π u ↔ g.val * u.val * g.val⁻¹ * u.val⁻¹ ∈ N.Scalars := by
    rw [localAut_apply,← mul_inv_eq_one,← map_inv,← map_mul,(z.family.slot i).kernel]
    rfl
  constructor
  · intro h u
    exact (he u).mp (by rw [h,MulAut.one_apply])
  intro h
  apply MulEquiv.ext
  intro t
  obtain ⟨u,rfl⟩ := (z.family.slot i).onto t
  exact (he u).mpr (h u)

end GI.Vector.Affine.Frame.Selection
