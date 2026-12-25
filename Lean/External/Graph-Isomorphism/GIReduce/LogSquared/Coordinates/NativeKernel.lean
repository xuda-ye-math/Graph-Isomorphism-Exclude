module

public import GIReduce.LogSquared.Coordinates.NativeFamily
public import GIReduce.LogSquared.Coordinates.JoinedKernel

@[expose] public section

/-!
# The refined label action descends through the original vector image
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)

omit [DecidableEq P] in
theorem fourth_invisible {g : N.G} (hg : g ∈ N.action.left.ker) :
    ∃ a : N.powerBase.K, ∀ v, C.movingSystem.fourth.move g v i = a • v i := by
  have hf : C.activePerm g i = i := DFunLike.congr_fun
    (MonoidHom.mem_ker.mp (C.invisible_perm hg)) i
  let u : C.slotFix i := ⟨g,(SlotOrbit.mem_fix _ _ _).mpr hf⟩
  obtain ⟨b,hb⟩ := C.fixedKernel i u (C.movingAut_invisible i u hg)
  refine ⟨((b ^ 4 : N.powerBase.Kˣ) : N.powerBase.K),fun v => ?_⟩
  refine (C.movingSystem.atSlot_fourth i u v).symm.trans ?_
  exact (Normalized.fourth_scale ((C.fixedAction i).act u)
    (LinearEquiv.refl N.powerBase.K _) b hb (v i)).trans
      (congrArg (((b ^ 4 : N.powerBase.Kˣ) : N.powerBase.K) • ·) (Pieces.fourth_refl _))

set_option maxHeartbeats 650000 in
theorem invisible {g : N.G} (hg : g ∈ N.action.left.ker)
    (a : (joined C c main).I) : (joined C c main).labels.act a g = a := by
  let _ := C.fieldEquality
  have hi : N.powerBase.representation.act g = LinearMap.id :=
    LinearMap.ext ((N.action.left_eq_one _).mp hg)
  have hid : ∀ v, (Frame.FourthPower.change N.powerBase.K N.powerBase.representation).act g v = v := by
    intro v
    change ((N.powerBase.representation.act g).baseChange N.powerBase.K) v = v
    rw [hi,LinearMap.baseChange_id]
    rfl
  exact (refined C c main).invisible C.indexedLines
    (Join.realization (π := C.activePerm) (C.refined N.powerBase.K)) (positive C) g
    (simple_invisible C hg)
    (Join.Quartic.invisible_line (π := C.activePerm) (C.refined N.powerBase.K)
      C.indexedLines hid)
    (fun x => DFunLike.congr_fun (MonoidHom.mem_ker.mp (C.invisible_perm hg)) x)
    (fun x => fourth_invisible C x hg) a

theorem relative :
    N.action.left.ker ≤ (joined C c main).labels.toPerm.ker := by
  intro g hg
  exact Equiv.Perm.ext (invisible C c main (N.action.left.ker.inv_mem hg))

end Native
end

end GI.LogSquared.Coordinates

