module

public import GIReduce.Bound.Height.Local

@[expose] public section

/-!
# Assembling a product of local subgroups inside a frame

For each component take generators of the full preimage in the
kernel and apply that component's lift. The lifts themselves are not
assumed to be homomorphisms. Modulo the common denominator they are
exactly the individual coordinates.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Service Subgroup

variable {d : ℕ} {j : Internal d} (F : Frame j)
    (A : ∀ i, Subgroup (F.Part i)) (S : Fin F.m → List F.kernel)
    (hS : ∀ i, listGroup (S i) = (A i).comap (F.localMap i))

def family : Subgroup F.kernel := (Subgroup.pi Set.univ A).comap F.components

theorem family_iff (x : F.kernel) :
    x ∈ F.family A ↔ ∀ i, F.localMap i x ∈ A i := by
  rw [family,Subgroup.mem_comap,Subgroup.mem_pi]
  exact ⟨fun h i => h i (Set.mem_univ _),fun h i _ => h i⟩

theorem family_full : F.project.ker ≤ F.family A :=
  F.ker_eq.le.trans (F.components.ker_le_comap _)

theorem lift_family (i : Fin F.m) (x : F.kernel) (hx : F.localMap i x ∈ A i) :
    F.lift i x ∈ F.family A := by
  apply (F.family_iff A _).mpr
  intro l
  by_cases he : i = l
  · subst l
    exact (show F.localMap i (F.lift i x) = F.localMap i x from
      Subtype.ext (F.same i x)).symm ▸ hx
  rw [show F.localMap l (F.lift i x) = 1 from Subtype.ext (F.different i l he x)]
  exact one_mem _

def lifted := (List.finRange F.m).flatMap fun i => (S i).map (F.lift i)

theorem lifted_length (L : ℕ) (h : ∀ i, (S i).length ≤ L) :
    (F.lifted S).length ≤ F.m * L := by
  rw [lifted,List.length_flatMap]
  refine (List.sum_le_length_nsmul _ L ?_).trans ?_
  · intro n hn
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hn
    rw [List.length_map]
    exact h i
  simp

def assemble := F.heightDomain.reduce (F.lifted S ++ F.rels)

theorem assemble_length : (F.assemble S).length ≤ j.degree ^ 2 := by
  simpa only [assemble,Fintype.card_fin] using F.heightDomain.reduce_bound (F.lifted S ++ F.rels)

theorem assemble_full : F.project.ker ≤ listGroup (F.assemble S) := by
  rw [assemble,Domain.reduce_eq,listGroup_append,F.rels_eq,F.ker_eq]
  exact le_sup_right

include hS in
theorem assemble_le : listGroup (F.assemble S) ≤ F.family A := by
  rw [assemble,Domain.reduce_eq,listGroup_append,F.rels_eq,← F.ker_eq]
  refine sup_le ((closure_le _).mpr ?_) (F.family_full A)
  intro x hx
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp (show x ∈ F.lifted S from hx)
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  exact F.lift_family A i k ((hS i).le (subset_closure hk))

theorem lift_assembled (i : Fin F.m) (x : F.kernel) (hx : x ∈ listGroup (S i)) :
    F.lift i x ∈ listGroup (F.assemble S) := by
  rw [← comap_map_eq_self (F.assemble_full S),Subgroup.mem_comap]
  change j.cover.project (F.lift i x).val ∈ _
  rw [F.value]
  apply (show listGroup (S i) ≤ ((listGroup (F.assemble S)).map F.project).comap (F.factor i)
    from ?_) hx
  apply (closure_le _).mpr
  intro k hk
  refine ⟨F.lift i k,?_,F.value i k⟩
  rw [assemble,Domain.reduce_eq]
  exact subset_closure (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨k,hk,rfl⟩⟩))

include hS in
theorem supported_family (l : List (Fin F.m)) (x : F.kernel) (hx : x ∈ F.family A)
    (h : ∀ i, i ∉ l → F.factor i x = 1) : x ∈ listGroup (F.assemble S) := by
  induction l generalizing x with
  | nil => exact F.assemble_full S ((F.separate x).mp (fun i => h i List.not_mem_nil))
  | cons i l ih =>
    have hv := (F.family_iff A x).mp hx i
    have hm := F.lift_assembled S i x ((hS i).ge hv)
    have hc := (F.family A).mul_mem ((F.family A).inv_mem (F.lift_family A i x hv)) hx
    have he := ih _ hc (by
      intro a ha
      rw [map_mul,map_inv]
      by_cases hh : i = a
      · subst a
        rw [F.same,inv_mul_cancel]
      rw [F.different i a hh,h a (by simp [Ne.symm hh,ha]),inv_one,mul_one])
    exact (mul_mem_cancel_left ((listGroup _).inv_mem hm)).mp he

include hS in
theorem assemble_eq : listGroup (F.assemble S) = F.family A :=
  le_antisymm (F.assemble_le A S hS) (fun x hx =>
    F.supported_family A S hS (List.finRange _) x hx fun i hi => (hi (List.mem_finRange i)).elim)

end GI.Faithful.Ordinary.Frame

