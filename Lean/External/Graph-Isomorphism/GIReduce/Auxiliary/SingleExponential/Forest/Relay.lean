module

public import GIReduce.Auxiliary.SingleExponential.Forest.Retain

@[expose] public section

/-!
# Returning a restriction from the current subgroup

A normalized subproblem uses labels in the current subgroup. Restore
the old right translate only on the representative. For a proper
restriction use the ordered list sent by the child.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Recursion.Frame

open Forest

variable {q : Instance} (x : Frame history q) {S : Set x.K} {hS : TernaryClosed S}
    {m : ℕ} {hm : 0 < m}
    (target : ∀ g : x.K, g ∈ S ↔ g.val * x.z ∈ q.T)

include target in
theorem relay_target : (fun g : x.K => g.val * x.z) '' S = q.target x.K x.z := by
  rw [show S = {g : x.K | g.val * x.z ∈ q.T} from Set.ext target]
  exact q.restore x.K x.z

theorem map_proper (l : List x.K) (h : listGroup l < ⊤) :
    listGroup (l.map x.K.subtype) < x.K := by
  have e := (Subgroup.map_lt_map_iff_of_injective x.K.subtype_injective).mpr h
  rw [Subgroup.map_top, Subgroup.subtype_range] at e
  rwa [listGroup_map]

def relay (r : (q.onSubgroup x.K S hS m hm).Restriction ⊤ 1) : x.Restriction := by
  have eq := x.relay_target target
  cases r with
  | empty he =>
    apply Instance.Restriction.empty
    have h : S = ∅ := (Set.inter_eq_self_of_subset_left
      (show S ⊆ RightSet (⊤ : Subgroup x.K) 1 from fun _ _ => Subgroup.mem_top _)).symm.trans he
    rw [← eq,h,Set.image_empty]
  | full hf =>
    apply Instance.Restriction.full
    intro g hg
    have h := (target ⟨g * x.z⁻¹,hg⟩).mp (hf (Subgroup.mem_top _))
    simpa only [inv_mul_cancel_right] using h
  | proper l r hs _ contains =>
    let b := (q.onSubgroup x.K S hS m hm).D
    let compressed := compressWith b.test l
    have hc : listGroup compressed = listGroup l := listGroup_compressWith b.correct l
    refine .proper (compressed.map x.K.subtype) (r.val * x.z)
      (x.map_proper compressed (hc.trans_lt hs)) ((mul_mem_rightSet ..).mpr r.property) ?_
    rw [← eq, listGroup_map, hc]
    rintro _ ⟨g,hg,rfl⟩
    have h : g * r⁻¹ ∈ listGroup l := contains ⟨hg,Subgroup.mem_top _⟩
    rw [mem_rightSet]
    exact ⟨g * r⁻¹,h,by simp [mul_assoc]⟩

end GI.Auxiliary.SingleExponential.Recursion.Frame
