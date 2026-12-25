module

public import GITheory.LogSquared.Classical.PolarForm

@[expose] public section

/-!
# Removing the quadratic defect in every characteristic
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

namespace Heads
variable (B : Heads Q G) (D : Extension G E) (P : Plane Q)

def defect (v : W) := D.pair B.g (B.X v)

theorem defect_over (v : W) : D.π (B.defect D v) = B.Z (Q v) * B.Y v := by
  rw [defect,D.project,B.move]

theorem defect_comm (v : W) (t : F) :
    Commute (B.defect D v) (B.centralValue D P t) :=
  B.quiet_lift D (by rw [B.defect_over]; exact (B.quiet_Z _).mul (B.quiet_Y _))
    (B.central_over D P t)

theorem cross_defect (v w : W) :
    ⁅D.lift (B.X v),B.defect D w⁆ = B.C D v w := by
  rw [D.independent (D.over _) (B.defect_over D w),D.right,
    B.silent D (B.quiet_X v),one_mul]
  · rfl
  exact B.quiet_lift D (by rw [D.over]; exact B.quiet_Z _) (B.project_C D v w)

def corrected (v : W) := B.defect D v * B.centralValue D P (-Q v)

theorem over (v : W) : D.π (B.corrected D P v) = B.Y v := by
  have hz : B.Z 0 = 1 := by
    have hm := B.z_add 0 0
    rw [zero_add] at hm
    exact (mul_left_cancel ((mul_one _).trans hm)).symm
  rw [corrected,(B.defect_comm D P v _).eq,map_mul,B.central_over,B.defect_over,
    ← mul_assoc,← B.z_add,neg_add_cancel,hz,one_mul]

theorem equivariant (h : omegaGroup Q) (a : E) (ha : D.π a = B.H h) (v : W) :
    MulAut.conj a (B.corrected D P v) = B.corrected D P (h.val v) := by
  have hc := B.quiet_lift D (a := a) (by rw [ha]; exact B.quiet_H h)
    (B.central_over D P (-Q v))
  have hi := (mem_group Q h.val).mp (Subgroup.commutator_le_self _ h.property)
  rw [corrected,corrected,map_mul,Extension.conj_fixed hc,defect,D.transport,ha,
    Extension.conj_fixed (B.fix_g h),B.conj_X,hi]
  rfl

variable {P} (A : Chart P)
include A

theorem defect_add (v w : W) : B.defect D (v+w) = B.defect D v *
    B.defect D w * B.centralValue D P (polar Q v w) := by
  have he : D.π (D.lift (B.X v) * D.lift (B.X w)) = B.X (v+w) := by
    rw [map_mul,D.over,D.over,B.x_add]
  have hc := B.cross_defect D v w
  rw [B.factor D A,commutatorElement_def] at hc
  have ht := congrArg (· * B.defect D w) hc
  rw [inv_mul_cancel_right,← (B.defect_comm D P w _).eq] at ht
  rw [defect,← D.independent (D.over _) he,commutatorElement_mul_right_eq_mul_conj]
  rw [mul_assoc _ (D.lift (B.X v)),mul_assoc]
  change B.defect D v * (D.lift (B.X v) * B.defect D w * _ ) = _
  rw [ht,mul_assoc]

theorem corrected_add (v w : W) :
    B.corrected D P (v+w) = B.corrected D P v * B.corrected D P w := by
  unfold corrected
  rw [B.defect_add D A,mul_assoc,← B.central_add,QuadraticMap.map_add Q,
    show polar Q v w + -(Q v + Q w + polar Q v w) = -Q v + -Q w by abel,
    B.central_add,← mul_assoc,← mul_assoc,
    mul_assoc (B.defect D v) (B.defect D w),(B.defect_comm D P w _).eq,← mul_assoc]

end Heads

end GI.LogSquared.Classical.Polar
