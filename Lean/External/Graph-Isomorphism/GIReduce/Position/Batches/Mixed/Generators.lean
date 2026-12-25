module

public import GIReduce.Position.Batches.Mixed.Roster

@[expose] public section

/-!
# Generators for the actual recursive subgroup

First compute the row stabilizer and the kernel of the bounded cut
observation. Project the Schreier generators of that kernel to the
retained complement. No enumeration of the complementary group occurs.
-/

namespace GI.Position.Batches.Mixed

open Tables

variable {S : Type*} [Group S] (K : Subgroup S) (s : List S) (hs : listGroup s = K)

def internalGenerators : List K :=
  s.pmap (P := fun g => g ∈ K) (fun g hg => ⟨g,hg⟩) (fun _ hg => hs.le
    (Subgroup.subset_closure hg))

theorem internalGenerators_top : listGroup (internalGenerators K s hs) = ⊤ := by
  apply Subgroup.map_injective K.subtype_injective
  rw [← listGroup_map,Subgroup.map_top,Subgroup.subtype_range,internalGenerators,List.map_pmap]
  exact (congrArg listGroup ((List.pmap_eq_map (f := id) _).trans (List.map_id s))).trans hs

namespace Layout

variable {G X L : Type} {ι : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
  [Group L] [Finite L] (A : Layout G X ι) (η : L →* A.ambient)
  (p : Roster ((subsets A.action).comap η)) (i : p.Index) (us : List L)
  (hu : listGroup us = ⊤)

def kernelList : List (p.action.stabilizer i) :=
  let χ := A.watcher η p i
  smallGenerators χ.ker (fun l => decide (χ l = 1))
    (fun _ => by rw [decide_eq_true_eq,MonoidHom.mem_ker])
    (stabRows us p.action i) (48^(p.atRow i).card)

include hu in
theorem kernelList_spec :
    listGroup (A.kernelList η p i us) = (A.watcher η p i).ker ∧
    (A.kernelList η p i us).length ≤ 48^(p.atRow i).card * (2*(p.points.length*(2*us.length))) := by
  let χ := A.watcher η p i
  have h := smallGenerators_spec χ.ker (fun l => decide (χ l = 1))
    (fun _ => by rw [decide_eq_true_eq,MonoidHom.mem_ker]) _ _
    (stabRows_generated us p.action i hu) (A.row_index η p i)
  have hk := stabRows_length us p.action i
  rw [Fintype.card_fin] at hk
  exact ⟨h.1,h.2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk))⟩

def projectedGenerators : List (A.retainedGroup η p i) :=
  (internalGenerators _ _ (A.kernelList_spec η p i us hu).1).map
    (A.project (p.atRow i) (A.stabMap η p i) (A.rowStable η p i)).rangeRestrict

theorem projectedGenerators_top : listGroup (A.projectedGenerators η p i us hu) = ⊤ := by
  rw [projectedGenerators,listGroup_map,internalGenerators_top,
    Subgroup.map_top_of_surjective _ (MonoidHom.rangeRestrict_surjective _)]

theorem projectedGenerators_length :
    (A.projectedGenerators η p i us hu).length ≤
      48^(p.atRow i).card * (2*(p.points.length*(2*us.length))) := by
  rw [projectedGenerators,List.length_map,internalGenerators,List.length_pmap]
  exact (A.kernelList_spec η p i us hu).2

end Layout
end GI.Position.Batches.Mixed
