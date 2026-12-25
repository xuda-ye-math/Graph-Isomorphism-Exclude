module

public import GITheory.Abelian.Types.RowsDirect
public import GITheory.Group.Maps
public import Mathlib.Algebra.Group.Subgroup.Finite

@[expose] public section

/-!
# Generating the synchronized source and the chart denominator

The generation argument applies to every compatible table. One global
list and one kernel list generate the synchronized group. Lists for the
individual invisible subgroups generate the denominator independently.
-/

namespace GI.Abelian.Types.Projection.Rows

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} (S : p.Rows I)

variable [DecidableEq I] (rows : List I) (s : List G) (k : List H)

def insertAll (u : I → List H) := rows.flatMap fun i => (u i).map (S.single i)

theorem insert_length (u : I → List H) (m : ℕ) (h : ∀ i, (u i).length ≤ m) :
    (S.insertAll rows u).length ≤ rows.length * m := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    rw [insertAll,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,add_comm (l.length * _)]
    exact Nat.add_le_add (h i) ih

def generators := s.map S.together ++ S.insertAll rows (fun _ => k)

theorem generators_length :
    (S.generators rows s k).length = s.length + rows.length * k.length := by
  simp only [generators,insertAll,List.length_append,List.length_map,List.length_flatMap,
    List.map_const',List.sum_replicate,smul_eq_mul]

theorem insert_eq (hr : ∀ i, i ∈ rows) (u : I → List H)
    (A : Subgroup S.group) (ha : A ≤ S.outer.ker)
    (h : ∀ f : I → H, S.separately f ∈ A ↔ ∀ i, f i ∈ listGroup (u i)) :
    listGroup (S.insertAll rows u) = A := by
  have := Fintype.ofList rows hr
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hi
    apply (h (Pi.mulSingle i g)).mpr
    intro j
    by_cases hj : j = i
    · subst j
      rw [Pi.mulSingle_eq_same]
      exact Subgroup.subset_closure hg
    · rw [Pi.mulSingle_eq_of_ne hj]
      exact Subgroup.one_mem _
  · intro z hz
    obtain ⟨f,rfl⟩ := S.separately_range.ge (ha hz)
    change f ∈ (listGroup (S.insertAll rows u)).comap S.separately
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    have hs : listGroup (u i) ≤ (listGroup (S.insertAll rows u)).comap (S.single i) := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      exact Subgroup.subset_closure (List.mem_flatMap.mpr ⟨i,hr i,List.mem_map.mpr ⟨g,hg,rfl⟩⟩)
    exact hs ((h f).mp hz i)

theorem generated (hr : ∀ i, i ∈ rows) (hs : listGroup s = ⊤) (hk : listGroup k = ⊤) :
    listGroup (S.generators rows s k) = ⊤ := by
  have he : listGroup (S.insertAll rows (fun _ => k)) = S.outer.ker := by
    apply S.insert_eq rows hr _ _ le_rfl
    exact fun _ => iff_of_true (MonoidHom.mem_ker.mpr rfl) (fun _ => hk.ge (Subgroup.mem_top _))
  rw [generators,listGroup_append,listGroup_map,hs,Subgroup.map_top,he,← top_inf_eq S.outer.ker]
  apply generated_by_image_kernel _ le_top
  apply le_antisymm (Subgroup.map_mono le_top)
  rintro _ ⟨z,_,rfl⟩
  exact ⟨_,⟨p.lift (S.outer z),rfl⟩,p.right_inv _⟩

theorem denominator_generated [H.Normal] {K : I → Type*} [∀ i, Group (K i)]
    (D : S.Factors K) (u : I → List H) (hr : ∀ i, i ∈ rows)
    (hk : ∀ i, listGroup (u i) = (D.project i).ker) :
    listGroup (S.insertAll rows u) = D.denote.ker := by
  rw [D.denote_kernel]
  exact S.insert_eq rows hr u _ D.inside fun f =>
    (D.invisible f).trans (forall_congr' fun i => by rw [hk])

end GI.Abelian.Types.Projection.Rows
