module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Witness

@[expose] public section

/-!
# A kernel test for the image axis

Conjugate a generating list for the source kernel and apply a candidate
simple projection to it. Exactly one candidate yields the trivial list.
Indeed, distinct axes have incomparable kernels by isolation.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Service
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Affine.Height

variable {d : ℕ} {j : Internal d} (F : Frame j) (g : j.cover.group) (a b : F.Axis)

def transported : List F.Total :=
  (testList F a).map (MulAut.conjNormal g)

theorem transported_eq : listGroup (transported F g a) = (F.axisMap (F.axisMove g a)).ker := by
  let e : MulAut F.Total := MulAut.conjNormal g
  change listGroup ((testList F a).map e.toMonoidHom) = _
  rw [listGroup_map,testList_eq]
  ext w
  obtain ⟨u,rfl⟩ := e.surjective w
  change e.toMonoidHom u ∈ Subgroup.map e.toMonoidHom (F.axisMap a).ker ↔ _
  rw [Subgroup.mem_map_iff_mem (show Function.Injective e.toMonoidHom from e.injective),
    MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact (F.axisIso_ker g a u).symm

theorem kernel_le : (F.axisMap a).ker ≤ (F.axisMap b).ker ↔ a = b := by
  refine ⟨fun h => ?_,fun he => he ▸ le_rfl⟩
  by_contra hn
  obtain ⟨w,hw⟩ := exists_ne (1 : F.Atom b)
  have hz : F.isolate b w ∈ (F.axisMap a).ker := F.isolate_away b a (Ne.symm hn) w
  exact hw ((F.isolate_here b w).symm.trans (MonoidHom.mem_ker.mp (h hz)))

theorem test_eq :
    Service.trivial ((transported F g a).map (action (simple F b))) ↔ F.axisMove g a = b := by
  rw [Service.trivial_iff]
  erw [listGroup_map,transported_eq,Subgroup.map_eq_bot_iff,
    First.Quartic.Inflation.Affine.Height.action,MonoidHom.ker_comp_of_injective _ _ (target (simple F b)).faithful]
  exact kernel_le F _ b

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
