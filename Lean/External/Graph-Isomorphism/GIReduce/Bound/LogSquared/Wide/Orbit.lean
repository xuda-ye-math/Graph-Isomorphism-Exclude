module

public import GIReduce.Bound.LogSquared.Wide.Exit
public import GITheory.Group.Services.Search.OrbitKernel
public import GIReduce.Auxiliary.Normalization.Number

@[expose] public section

/-!
# Testing the action on denominator orbits

The orbit action may have a kernel larger than the denominator.
Check it on the frame kernel by a restricted stabilizer chain before
using it as the second coordinate.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}
open GI.Bound GI.Faithful.Ordinary
namespace Origin
variable {j : Internal d} {F : Frame j} {w p : ℕ} {c : Rules}

open GI.Service
variable (j : Internal d)

def domain : Domain j.cover.group (Fin j.degree) where
  ρ := RightAction.ofPerm j.cover.group.subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact j.cover.group.subtype_injective
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def blocks := (domain j).orbits j.cover.project j.cover.relations
  (j.cover.denominator_generated.trans j.cover.ker_project.symm)

def count := (blocks j).points.length

theorem count_le : count j ≤ j.degree := by
  rw [count,Partition.points]
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_map,Domain.length,Fintype.card_fin]

def reindex : Quotient (blocks j).r ≃ Fin (count j) :=
  Auxiliary.Normalization.Number.index (blocks j).points (blocks j).covers (List.nodup_dedup _)

def visible : j.cover.group →* Perm (count j) :=
  (reindex j).permCongrHom.toMonoidHom.comp (blocks j).action.toPerm

theorem visible_kernel : (visible j).ker = (domain j).orbitKernel j.cover.project := by
  ext x
  rw [visible,MonoidHom.mem_ker,MonoidHom.comp_apply]
  change (reindex j).permCongrHom ((blocks j).action.toPerm x) = 1 ↔
    (blocks j).action.toPerm x = 1
  rw [← map_one (reindex j).permCongrHom,(reindex j).permCongrHom.injective.eq_iff]

theorem killed : j.cover.denominator ≤ (visible j).ker := by
  rw [visible_kernel]
  exact j.cover.ker_project.ge.trans ((domain j).ker_le_orbitKernel j.cover.project)

variable (F : Frame j)
def remaining := (domain j).ρ.kernelList (blocks j).action (domain j).points
  (blocks j).points F.generators

theorem remaining_eq :
    listGroup (remaining j F) = F.kernel ⊓ (visible j).ker := by
  rw [remaining,RightAction.kernelList_correct _ _ _ _ _ (blocks j).covers
    ((domain j).ρ.sum_base_of_faithful _ _ _ (domain j).covers (domain j).faithful _),
    F.generated,visible_kernel]
  rfl

def separates := (remaining j F).all ((domain j).member j.cover.relations)

theorem separates_iff :
    separates j F ↔ F.kernel ⊓ (visible j).ker = j.cover.denominator := by
  have h : j.cover.denominator ≤ F.kernel ⊓ (visible j).ker := le_inf F.full (killed j)
  rw [← remaining_eq] at h ⊢
  rw [le_antisymm_iff (a := listGroup (remaining j F)),and_iff_left h,separates,List.all_eq_true,listGroup,Subgroup.closure_le]
  simp only [Domain.member_iff,j.cover.denominator_generated]
  rfl

end Origin
end GI.LogSquared.Wide
