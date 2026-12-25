module

public import GITheory.Position.Support

@[expose] public section

/-!
# Marking a finite forest

Mark the largest regions where the lift is not pointwise silent.
If a region is maximal in this set then the lift either preserves a
root or fixes the children of its parent. It can therefore be observed
at this node. Maximality also prevents a repeated charge on one path.
-/

noncomputable section
namespace GI.Position

universe u v w z

structure Forest {S : Type u} {X : Type v} [Group S] (D : Slots S X) (ι : Type w) where
  region : ι → Finset X
  obs : ι → Observation.{u,z} S
  nested : ∀ i j, i ≠ j → ¬ Disjoint (region i) (region j) →
    region i ⊂ region j ∨ region j ⊂ region i
  parent : ∀ i, (obs i).C = ⊤ ∨
    ∃ j, region i ⊂ region j ∧ (obs j).silent ≤ (obs i).C
  leaf : ∀ x, ∃ i, x ∈ region i ∧ (obs i).silent ≤ D.idle x

namespace Forest

variable {S X ι : Type*} [Group S] {D : Slots S X} (F : Forest D ι)

def maximal (K : Subgroup S) (i : ι) : Prop :=
  ¬ K ≤ (F.obs i).silent ∧ ∀ j, F.region i ⊂ F.region j → K ≤ (F.obs j).silent

theorem stabilized {K : Subgroup S} {i : ι} (h : F.maximal K i) :
    K ≤ (F.obs i).C := by
  rcases F.parent i with ht | ⟨j, hj, he⟩
  · exact ht.symm ▸ le_top
  · exact (h.2 j hj).trans he

variable [Fintype ι]

open scoped Classical in
def marks (K : Subgroup S) : Finset ι := Finset.univ.filter (F.maximal K)

@[simp] theorem mem_marks {K : Subgroup S} {i : ι} : i ∈ F.marks K ↔ F.maximal K i := by
  simp [marks]

theorem disjoint (K : Subgroup S) : (↑(F.marks K) : Set ι).PairwiseDisjoint F.region := by
  intro i hi j hj hne
  have a := F.mem_marks.mp hi
  have b := F.mem_marks.mp hj
  by_contra h
  rcases F.nested i j hne h with lt | gt
  · exact b.1 (a.2 _ lt)
  · exact a.1 (b.2 _ gt)

theorem cover [Fintype X] [DecidableEq X] (K : Subgroup S) :
    D.support K ⊆ (F.marks K).biUnion F.region := by
  classical
  intro x hx
  let s := Finset.univ.filter fun i => x ∈ F.region i ∧ ¬ K ≤ (F.obs i).silent
  have hs : s.Nonempty := by
    obtain ⟨i, hi, he⟩ := F.leaf x
    exact ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, hi, fun h => D.mem_support.mp hx (h.trans he)⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s (fun i => (F.region i).card) hs
  obtain ⟨_, hm, he⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_biUnion.mpr ⟨i,F.mem_marks.mpr ⟨he, ?_⟩,hm⟩
  intro j h
  by_contra hn
  exact (Finset.card_lt_card h).not_ge (hmax j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1 hm,hn⟩))

variable {B : Subgroup S} {T : Type*} [Group T] {p : B →* T}

theorem read_mark (L : Lift p) {i : ι} (hi : i ∈ F.marks (L.J.map B.subtype)) :
    (F.obs i).reads L :=
  ⟨F.stabilized (F.mem_marks.mp hi), (F.mem_marks.mp hi).1⟩

theorem index_mark [Finite S] [IsSimpleGroup T] [Group.IsPerfect T] (L : Lift p) {i : ι}
    (hi : i ∈ F.marks (L.J.map B.subtype)) :
    (F.obs i).size (p.ker.map B.subtype) * Nat.card T = (F.obs i).size B :=
  (F.obs i).read_size L (F.read_mark L hi)

end Forest
end GI.Position
