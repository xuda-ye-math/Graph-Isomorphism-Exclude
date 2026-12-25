module

public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Global

@[expose] public section

/-!
# A structural record on the actual slot fibers

The width bounds every slot, including trivial slots still present
in the numbered cover. The part list records only the nontrivial
local groups. Retention is paid by the actual structural mass.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Tasks GI.Bound GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j)

def slotSize (i : Fin F.m) := (Finset.univ.filter (fun y => F.owner y = i)).card

def slotWidth := Finset.univ.sup F.slotSize

theorem slot_le (i : Fin F.m) : F.slotSize i ≤ F.slotWidth :=
  Finset.le_sup (f := F.slotSize) (Finset.mem_univ i)

theorem slotWidth_le : F.slotWidth ≤ j.degree := by
  apply Finset.sup_le
  exact fun _ _ => (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem slotSize_card (i : Fin F.m) :
    F.slotSize i = Fintype.card {y // F.owner y = i} :=
  (Fintype.card_subtype _).symm

theorem slotSum : ∑ i, F.slotSize i = j.degree := by
  have h := Fintype.sum_fiberwise F.owner (fun _ => 1 : Fin j.degree → ℕ)
  simpa only [F.slotSize_card,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    Fintype.card_fin] using h

noncomputable def retained := Finset.univ.filter (fun i => 0 < mass (F.Part i))

theorem retained_iff (i : Fin F.m) : i ∈ F.retained ↔ Nontrivial (F.Part i) := by
  rw [retained,Finset.mem_filter,and_iff_right (Finset.mem_univ i)]
  refine ⟨fun h => ?_,fun _ => mass.pos _⟩
  by_contra hn
  have hs := not_nontrivial_iff_subsingleton.mp hn
  exact h.ne' (mass.zero _)

theorem retained_count : F.retained.card ≤ F.taskMass := by
  have h : ∑ _i ∈ F.retained, 1 ≤ ∑ i ∈ F.retained, mass (F.Part i) :=
    Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at h
  exact h.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

noncomputable def localRecord : Record where
  label := F.taskLabel
  mass := F.taskMass
  width := F.slotWidth
  parts := F.retained.toList.map F.slotSize
  each _ h := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact F.slot_le i
  retained := by
    rw [List.length_map,Finset.length_toList]
    exact_mod_cast F.retained_count

theorem record_parts : F.localRecord.parts.sum = ∑ i ∈ F.retained, F.slotSize i := by
  exact Finset.sum_map_toList _ _

theorem retained_degree : F.localRecord.parts.sum ≤ j.degree := by
  rw [F.record_parts,← F.slotSum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end GI.Faithful.Ordinary.Frame
