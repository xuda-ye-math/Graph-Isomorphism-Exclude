module

public import GIReduce.Algebra.Finite.Selection.Image
public import GITheory.Group.Maps.Normal

@[expose] public section

/-!
# Candidate normal sections of a small layer

List the right cosets of the scalar subgroup inside the layer. Adjoin
the normal closure of one representative at a time to the scalar
subgroup. Every nontrivial normal section inside the layer contains one
of the resulting nontrivial candidates.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open GI.Position.Batches Transport Subgroup

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    (N : Frame p P) (a d : List N.G)

def layerTest (x : listGroup d) : Bool := Sift.fastMember N.π N.points a x.val

theorem layerTest_iff (x : listGroup d) :
    N.layerTest a d x ↔ x ∈ (listGroup a).subgroupOf (listGroup d) :=
  Sift.fastMember_correct N.π N.faithful N.points N.full a x.val

def representatives : List N.G :=
  let K := (listGroup a).subgroupOf (listGroup d)
  let gs := asMembers (listGroup d) d rfl
  (tails K (N.layerTest a d) (N.layerTest_iff a d) gs (N.dimension^2)).map (listGroup d).subtype

theorem reps_inside {x : N.G} (hx : x ∈ N.representatives a d) : x ∈ listGroup d := by
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact y.property

variable (hi : (listGroup a).relIndex (listGroup d) ≤ N.dimension^2)
include hi

theorem representatives_spec :
    (N.representatives a d).length ≤ N.dimension^2 ∧
    ∀ x ∈ listGroup d, ∃ y ∈ N.representatives a d, x*y⁻¹ ∈ listGroup a := by
  have he := tails_spec _ (N.layerTest a d) (N.layerTest_iff a d) (asMembers _ d rfl) _
    (asMembers_generated _ _ _) hi
  rw [representatives,List.length_map]
  refine ⟨he.1,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := he.2 ⟨x,hx⟩
  exact ⟨_,List.mem_map_of_mem hy,he⟩

omit hi in
def candidate (x : N.G) : List N.G :=
  N.compact (a ++ NormalList.compute N.π N.points N.gens [x])

omit hi in
theorem candidate_eq (x : N.G) :
    listGroup (N.candidate a x) = listGroup a ⊔ normalClosure {x} := by
  rw [candidate,N.compact_eq,listGroup_append,
    NormalList.correct _ _ _ _ N.faithful N.full N.generated]
  simp

omit hi in
def trials : List (List N.G) := (N.representatives a d).map (N.candidate a)

theorem trials_length :
    (N.trials a d).length ≤ N.dimension^2 ∧
      ∀ t ∈ N.trials a d, t.length ≤ Nat.card P * Nat.card P := by
  rw [trials,List.length_map,List.forall_mem_map]
  exact ⟨(N.representatives_spec a d hi).1,fun _ _ => N.compact_length _⟩

variable [(listGroup a).Normal] [(listGroup d).Normal]

omit hi in
theorem trial_spec (ha : listGroup a ≤ listGroup d) (t : List N.G) (ht : t ∈ N.trials a d) :
    (listGroup t).Normal ∧ listGroup a ≤ listGroup t ∧ listGroup t ≤ listGroup d := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  rw [N.candidate_eq]
  exact ⟨inferInstance,le_sup_left,sup_le ha (Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (N.reps_inside a d hx)))⟩

omit [(listGroup a).Normal] [(listGroup d).Normal] in
theorem trials_refine (B : Subgroup N.G) [B.Normal] (ha : listGroup a < B)
    (hb : B ≤ listGroup d) :
    ∃ t ∈ N.trials a d, ¬ listGroup t ≤ listGroup a ∧ listGroup t ≤ B := by
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (B : Set N.G) ⊆ listGroup a from ha.not_ge)
  obtain ⟨y,hy,he⟩ := (N.representatives_spec a d hi).2 x (hb hx)
  have hxy : y ∈ B := B.inv_mem_iff.mp ((B.mul_mem_cancel_left hx).mp (ha.le he))
  have hne : y ∉ listGroup a := fun hy' => hx' (((listGroup a).mul_mem_cancel_right
    ((listGroup a).inv_mem hy')).mp he)
  refine ⟨_,List.mem_map.mpr ⟨y,hy,rfl⟩,?_⟩
  rw [N.candidate_eq]
  exact ⟨fun h => hne (h (Subgroup.mem_sup_right (Subgroup.subset_normalClosure (Set.mem_singleton y)))),
    sup_le ha.le (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hxy))⟩

end GI.FiniteAlgebra.Dispatch.Frame
