module

public import GIReduce.Bound.Height.Rows.Factor

@[expose] public section

/-!
# Ambient conjugation on the simple positions

Equality of the transported kernels determines the position.
This supplies the group law for the computed transporters without
choosing compatible orderings of isomorphic copies.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Height.Compute Subgroup Function

variable {d : ℕ} {j : Internal d} (F : Frame j) (g t : j.cover.group) (x : F.Axis)

noncomputable def axisMove : F.Axis :=
  ⟨F.slots g x.1,(F.factorTransport g x.1).slots x.2⟩

noncomputable def axisIso : F.Atom x ≃* F.Atom (F.axisMove g x) :=
  (F.factorTransport g x.1).value x.2

theorem axisIso_map (w : F.Total) :
    F.axisIso g x (F.axisMap x w) =
      F.axisMap (F.axisMove g x) (MulAut.conjNormal g w) :=
  (F.factorTransport g x.1).exact x.2 (F.localize x.1 w)

theorem axisIso_ker (w : F.Total) :
    F.axisMap (F.axisMove g x) (MulAut.conjNormal g w) = 1 ↔ F.axisMap x w = 1 := by
  rw [← F.axisIso_map,map_eq_one_iff _ (F.axisIso g x).injective]

theorem axisMove_one : F.axisMove 1 x = x := by
  apply F.axis_injective
  ext w
  simpa only [MonoidHom.mem_ker,map_one,MulAut.one_apply] using F.axisIso_ker 1 x w

theorem axisMove_mul : F.axisMove (g*t) x = F.axisMove g (F.axisMove t x) := by
  apply F.axis_injective
  apply Subgroup.ext
  intro z
  obtain ⟨w,rfl⟩ := (MulAut.conjNormal (g*t) : MulAut F.Total).surjective z
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,F.axisIso_ker,map_mul,MulAut.mul_apply,
    F.axisIso_ker,F.axisIso_ker]

noncomputable def axes : j.cover.group →* Equiv.Perm F.Axis :=
  MonoidHom.mk' (fun g => {
    toFun := F.axisMove g
    invFun := F.axisMove g⁻¹
    left_inv := fun x => by rw [← F.axisMove_mul,inv_mul_cancel,F.axisMove_one]
    right_inv := fun x => by rw [← F.axisMove_mul,mul_inv_cancel,F.axisMove_one]
  }) (fun g t => Equiv.ext (F.axisMove_mul g t))

theorem axes_inner : F.Total ≤ F.axes.ker := by
  intro y hy
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro i
  apply F.axis_injective
  apply Subgroup.ext
  intro z
  let c : F.Total := ⟨y,hy⟩
  obtain ⟨w,rfl⟩ := (MulAut.conjNormal y : MulAut F.Total).surjective z
  change F.axisMap (F.axisMove y i) (MulAut.conjNormal y w) = 1 ↔
    F.axisMap i (c*w*c⁻¹) = 1
  rw [F.axisIso_ker,map_mul,map_mul,map_inv,mul_inv_eq_one,mul_eq_left]

noncomputable def axisLate : Bool :=
  ((F.factors x.1).item x.2).later (F.filtration x.1).roots (F.filtration x.1).roots_eq

theorem axisLate_eq : F.axisLate x = late (F.Atom x) := Projection.later_eq _ _ _

theorem axisLate_move : F.axisLate (F.axisMove g x) = F.axisLate x := by
  rw [F.axisLate_eq,F.axisLate_eq,late_congr (F.axisIso g x)]

end GI.Faithful.Ordinary.Frame

