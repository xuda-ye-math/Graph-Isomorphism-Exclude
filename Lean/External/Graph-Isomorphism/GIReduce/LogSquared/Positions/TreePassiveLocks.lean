module

public import GIReduce.LogSquared.Positions.TreePassiveLedger
public import GIReduce.LogSquared.Positions.BlockNormalized

@[expose] public section

/-!
# Lifting the centre stabilizer from the enumerated section
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.LogSquared.Positions.Mixed.Blocks Blocks.Sections
variable {A k G : Type} [Ring A] [Field k] [Algebra k A] [Group G]
    {p : Layer A k G} {b : ℕ} (t : Presentation p b)

def lockList (i : t.I) :=
  t.s.filter fun g => decide (readArrow t.D i i g = readArrow t.D i i 1)

theorem lockList_eq (i : t.I) : listGroup (lockList t i) = Blocks.lock t.D i := by
  have hm (g : t.H) : g ∈ lockList t i ↔ g ∈ Blocks.lock t.D i := by
    rw [lockList,List.mem_filter,decide_eq_true_iff,arrow_coset t.D i i (t.D.W.act_one i),
        mem_rightSet,inv_one,mul_one]
    exact and_iff_right (t.allH g)
  apply le_antisymm
  · exact (Subgroup.closure_le _).mpr (fun g hg => (hm g).mp hg)
  · exact fun g hg => Subgroup.subset_closure ((hm g).mpr hg)

def lockLifts (i : t.I) := (lockList t i).map t.τ ++ t.kernel

theorem lockLifts_eq (i : t.I) : listGroup (lockLifts t i) = upstairs t.D i t.π := by
  have h : ((lockList t i).map t.τ).map t.π = lockList t i := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun x _ => t.section_ok x).trans (List.map_id _)
  rw [lockLifts,listGroup_append,t.generates,← Subgroup.comap_map_eq,← listGroup_map,
    h,lockList_eq,upstairs]

theorem lockLifts_length (i : t.I) :
    (lockLifts t i).length ≤ t.s.length + t.kernel.length := by
  rw [lockLifts,List.length_append,List.length_map]
  exact Nat.add_le_add (List.length_filter_le _ _) le_rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

