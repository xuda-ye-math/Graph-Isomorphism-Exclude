module

public import GIReduce.LogSquared.Tables.Lifts

@[expose] public section

/-!
# The outer restriction is exact

All generators preserve the permitted row group. Conversely an
independent move is reduced to the base by canceling the lift of
its own outer permutation after translation.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Tables

variable {G : Type} [Group G] {t : Grid G} (a : t.Assignment)
    (l : List (Perm t)) (W : Subgroup (Perm t)) (hc : Rectangle (entries t.cell))
    (hl : Covers t l W) (ha : a ∈ allowed t l)

include hl ha in
theorem gens_le : listGroup (gens a l) ≤ (a.frame hc).independent ⊓ outerGroup G W := by
  refine (Subgroup.closure_le _).mpr ?_
  intro w hw
  rcases List.mem_append.mp (show w ∈ gens a l from hw) with hs | hd
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hs
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact ⟨(a.frame hc).single_mem ((a.link_self hc _ _).mpr (Subgroup.subset_closure hz)),
      W.one_mem⟩
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
  exact ⟨difference a hc b, W.mul_mem ((hl _).mp (allowed_outer t hb))
    (W.inv_mem ((hl _).mp (allowed_outer t ha)))⟩

include hl ha in
theorem gens_eq : listGroup (gens a l) = (a.frame hc).independent ⊓ outerGroup G W := by
  apply le_antisymm (gens_le a l W hc hl ha)
  intro w hw
  have hπ : (w * a.coset.rep).outer ∈ l :=
    (hl _).mpr (W.mul_mem hw.2 ((hl _).mp (allowed_outer t ha)))
  have hvalid := ((a.frame hc).rightSet_iff (w * a.coset.rep)).mp
    ((mul_mem_rightSet _ _ _).mpr hw.1)
  obtain ⟨b,hb,he⟩ := allowed_complete t hπ (fun i => ⟨_,hvalid i⟩)
  let z := b.coset.rep * a.coset.rep⁻¹
  have hz : z ∈ listGroup (gens a l) := Subgroup.subset_closure
    (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b,hb,rfl⟩)))
  have ho : z.outer = w.outer := by
    change b.σ⁻¹ * a.coset.rep.outer⁻¹ = w.outer
    rw [he,Wreath.mul_outer,mul_inv_cancel_right]
  have hh : w * z⁻¹ ∈ listGroup (gens a l) :=
    base_mem a l hc _ ((a.frame hc).independent.mul_mem hw.1
      ((a.frame hc).independent.inv_mem (difference a hc b))) (by
        rw [Wreath.mul_outer,Wreath.inv_outer,ho,mul_inv_cancel])
  simpa only [inv_mul_cancel_right] using (listGroup (gens a l)).mul_mem hh hz

def left : GeneratorCoset (Product t) := ⟨gens a l,a.coset.rep⟩

include hl ha hc in
theorem left_iff (w : Product t) :
    w ∈ (left a l).solutions ↔
      (∀ i, w.base i ∈ entries t.cell i (w.outer⁻¹ i)) ∧ w.outer ∈ W := by
  rw [GeneratorCoset.solutions,left,gens_eq a l W hc hl ha,
    ← (a.frame hc).rightSet_iff w]
  have h : a.coset.rep.outer ∈ W := (hl _).mp (allowed_outer t ha)
  change (_ ∧ w.outer * a.coset.rep.outer⁻¹ ∈ W) ↔ (_ ∧ _)
  rw [W.mul_mem_cancel_right (W.inv_mem h)]
  rfl

end GI.LogSquared.Star
