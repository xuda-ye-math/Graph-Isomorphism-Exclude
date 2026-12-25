module

public import GITheory.Group.Sift.Orbit

@[expose] public section

/-!
# Computing generators of a point stabilizer

The correction of `g` is `g * r⁻¹`, where the transversal representative
`r` sends the base point to the same image as `g`. For a word followed by
one letter, its correction is the product of the previous correction and
one listed Schreier generator. This proves both inclusions without assuming
a faithful action.
-/

namespace GI.Sift

variable {G X : Type*} [Group G] (ρ : RightAction G X) (x : X) [DecidableEq X]

/-- Find the transversal element with the same base image as the argument.
The fallback is used only when sifting an element outside the orbit. -/
def representative (R : List G) (g : G) : G :=
  if ρ.act x g = x then 1
  else (R.find? fun r => decide (ρ.act x r = ρ.act x g)).getD 1

@[simp] theorem representative_fixed {g : G} (R : List G) (h : ρ.act x g = x) :
    representative ρ x R g = 1 := by rw [representative, ite_eq_left h]

theorem representative_mem {R : List G} (hR : (1 : G) ∈ R) (g : G) :
    representative ρ x R g ∈ R := by
  unfold representative
  split
  · exact hR
  · cases e : R.find? (fun r => decide (ρ.act x r = ρ.act x g)) with
    | none => exact hR
    | some r => exact List.mem_of_find?_eq_some e

theorem representative_image {R : List G} {g : G}
    (h : ∃ r ∈ R, ρ.act x r = ρ.act x g) :
    ρ.act x (representative ρ x R g) = ρ.act x g := by
  unfold representative
  split
  · next he => exact (ρ.act_one x).trans he.symm
  · cases e : R.find? (fun r => decide (ρ.act x r = ρ.act x g)) with
    | none =>
      obtain ⟨r, hr, he⟩ := h
      exact False.elim (List.find?_eq_none.mp e r hr (decide_eq_true he))
    | some r =>
      have hfound := List.find?_some e
      exact of_decide_eq_true hfound

theorem representative_congr (R : List G) {g h : G} (he : ρ.act x g = ρ.act x h) :
    representative ρ x R g = representative ρ x R h := by
  simp only [representative, he]

/-- The residual element after one level of sifting. -/
def residual (R : List G) (g : G) : G := g * (representative ρ x R g)⁻¹

theorem residual_fixed {R : List G} {g : G} (h : ∃ r ∈ R, ρ.act x r = ρ.act x g) :
    ρ.act x (residual ρ x R g) = x := by
  rw [residual, ρ.act_mul]
  exact (ρ.act_eq_iff x _ _).mp (representative_image ρ x h)

/-- Compute all one-letter corrections. The list includes identities and
repetitions, which can be removed by the compression routine. -/
def schreierList (s R : List G) : List G :=
  R.flatMap fun r => (letters s).map fun a => residual ρ x R (r * a)

theorem schreierList_length (s R : List G) :
    (schreierList ρ x s R).length = R.length * (2 * s.length) := by
  rw [schreierList, List.length_flatMap]
  simp

variable [Fintype X] (s : List G)

/-- A single exact stabilizer operation on the supplied generators. -/
def stabilizerList : List G := schreierList ρ x s (orbitReps ρ x s)

theorem stabilizerList_length :
    (stabilizerList ρ x s).length ≤ Fintype.card X * (2 * s.length) := by
  rw [stabilizerList, schreierList_length]
  exact Nat.mul_le_mul_right _ (orbitReps_length ρ x s)

theorem representative_inside (g : G) :
    representative ρ x (orbitReps ρ x s) g ∈ listGroup s :=
  orbitReps_inside _ _ _ _ (representative_mem ρ x (orbitReps_one _ _ _) g)

theorem residual_inside {g : G} (hg : g ∈ listGroup s) :
    residual ρ x (orbitReps ρ x s) g ∈ listGroup s ⊓ ρ.stabilizer x :=
  ⟨(listGroup s).mul_mem hg ((listGroup s).inv_mem (representative_inside ρ x s g)),
    residual_fixed ρ x (orbitReps_complete ρ x s hg)⟩

/-- All residuals of words in the input generators are products of the
computed one-letter corrections. -/
theorem residual_generated {g : G} (hg : g ∈ listGroup s) :
    residual ρ x (orbitReps ρ x s) g ∈ listGroup (stabilizerList ρ x s) := by
  apply word_induction hg
  · simp [residual]
  · intro t ht a ha ih
    let R := orbitReps ρ x s
    let r := representative ρ x R t
    have hr : r ∈ R := representative_mem ρ x (orbitReps_one ρ x s) t
    have he : ρ.act x r = ρ.act x t :=
      representative_image ρ x (orbitReps_complete ρ x s ht)
    have hm : representative ρ x R (r * a) = representative ρ x R (t * a) :=
      representative_congr ρ x R (by rw [ρ.act_mul, ρ.act_mul, he])
    have hstep : residual ρ x R (r * a) ∈ listGroup (stabilizerList ρ x s) :=
      Subgroup.subset_closure (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨a, ha, rfl⟩⟩)
    have h := (listGroup (stabilizerList ρ x s)).mul_mem ih hstep
    change t * r⁻¹ * (r * a * (representative ρ x R (r * a))⁻¹) ∈ _ at h
    rw [hm] at h
    simpa [residual, mul_assoc, R] using h

/-- Schreier's lemma for an arbitrary subgroup of the acting group.
The ambient type stays unchanged at the next level. -/
theorem stabilizerList_correct :
    listGroup (stabilizerList ρ x s) = listGroup s ⊓ ρ.stabilizer x := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp
      (show g ∈ schreierList ρ x s (orbitReps ρ x s) from hg)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    exact residual_inside ρ x s ((listGroup s).mul_mem
      (orbitReps_inside _ _ _ _ hr) (letters_mem ha))
  · intro g hg
    have h := residual_generated ρ x s hg.1
    rw [residual, representative_fixed _ _ _ hg.2, inv_one, mul_one] at h
    exact h

/-- One sift step, including the reverse direction for arbitrary elements
of the ambient group. -/
theorem sift_step_iff (g : G) :
    g ∈ listGroup s ↔ residual ρ x (orbitReps ρ x s) g ∈ listGroup (stabilizerList ρ x s) := by
  refine ⟨residual_generated ρ x s, ?_⟩
  intro h
  rw [stabilizerList_correct] at h
  simpa [residual] using (listGroup s).mul_mem h.1 (representative_inside ρ x s g)

end GI.Sift
