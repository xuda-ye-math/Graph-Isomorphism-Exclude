module

public import GIReduce.Bound.Height.Meeting.Kernel

@[expose] public section

/-!
# Producing the common denominator on the original numbered domain

The height computation is on the common top kernel. Transporting
its residual list to each selected row and setting all other rows
to the identity generates the independent denominator exactly.
-/

namespace GI.Faithful.Linked.Presented.Cuts

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (T : x.Cuts)

omit [Finite G] in
theorem patch_value (i : Fin k) (y : x.P.read.ker) :
    Copies.rows x.P (x.P.patch i y) i = Copies.rows x.P y i := by
  apply (Copies.patch x.P i).injective
  rw [Copies.patch_rows,Copies.patch_rows]
  exact Subtype.ext (x.P.patch_idempotent i y)

omit [Finite G] in
theorem patch_other (i j : Fin k) (h : i ≠ j) (y : x.P.read.ker) :
    Copies.rows x.P (x.P.patch i y) j = 1 := by
  apply (Copies.patch x.P j).injective
  rw [Copies.patch_rows,map_one]
  exact Subtype.ext (x.P.patch_other i j h y)

theorem patch_iff (i : Fin k) (y : x.P.read.ker) :
    (x.P.patch i y).val ∈ T.denominator ↔ Copies.rows x.P y i ∈ T.removed i := by
  rw [T.denominator_iff]
  constructor
  · intro h
    rw [← patch_value]
    exact h i
  intro h j
  by_cases e : i = j
  · subst j
    rw [patch_value]
    exact h
  rw [patch_other _ _ e]
  exact Subgroup.one_mem _

theorem parts :
    T.denominator = ⨆ i, (T.removed i).map (Copies.embed x.P i) := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    let B := ⨆ i, (T.removed i).map (Copies.embed x.P i)
    apply x.P.assemble (B.comap x.P.read.ker.subtype) y
    intro i
    exact le_iSup (fun j => (T.removed j).map (Copies.embed x.P j)) i
      (show (x.P.patch i y).val ∈ (T.removed i).map (Copies.embed x.P i) from
        ⟨_,(T.record_iff y).mp hy i,Copies.embed_rows x.P i y⟩)
  refine iSup_le fun i => ?_
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨y,hy,_⟩ := Copies.single x.P i v
  rw [← hy,Copies.embed_rows,T.patch_iff,hy]
  exact hv

variable [DecidableEq G]

noncomputable def choices (i : Fin k) : List x.P.top.ker :=
  if T.select i then x.residualList (T.level i) else []

theorem choices_eq (i : Fin k) :
    (listGroup (T.choices i)).map (x.P.original.coordinate i) = T.removed i := by
  unfold choices removed
  split
  · rw [x.residualList_eq]
    exact residual.map _ (@QuotientGroup.mk'_surjective _ _ _ (x.P.original.null_normal i)) _
  rw [show listGroup ([] : List x.P.top.ker) = ⊥ by simp [listGroup]]
  exact Subgroup.map_bot _

noncomputable def relations := Copies.relations x.P (List.finRange k) T.choices

theorem generated : listGroup T.relations = T.denominator := by
  rw [T.parts]
  have he (i : Fin k) : (T.removed i).map (Copies.embed x.P i) =
      listGroup ((T.choices i).map (x.P.embedAt i)) := by
    rw [← T.choices_eq,listGroup_map]
    exact Subgroup.map_map _ _ _
  simp only [he]
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
    exact le_iSup (fun j => listGroup ((T.choices j).map (x.P.embedAt j))) i (Subgroup.subset_closure hi)
  refine iSup_le fun i => (Subgroup.closure_le _).mpr ?_
  intro g hg
  exact Subgroup.subset_closure (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hg⟩)

theorem relations_short : T.relations.length ≤ k*m^2 := by
  rw [relations,Copies.relations_length]
  have h (l : List (Fin k)) : (l.map fun i => (T.choices i).length).sum ≤ l.length*m^2 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (m^2)]
      apply Nat.add_le_add _ ih
      unfold choices
      split
      · exact x.residual_short _
      exact Nat.zero_le _
  simpa only [List.length_finRange] using h (List.finRange k)

end GI.Faithful.Linked.Presented.Cuts
