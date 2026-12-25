module

public import GITheory.Group.Cover

@[expose] public section

/-!
# Combining branch answers by generator operations

The algorithm needs no membership oracle here. It drops empty answers,
takes the first remaining representative and lists the generators and
translated representatives of every successful branch. Correctness uses
ternary closure of the *union*, which is stronger than closure on each
branch separately.
-/

namespace GI

/-- A nonempty coset presented by generators and one solution. -/
structure GeneratorCoset (G : Type*) where
  generators : List G
  rep : G

namespace GeneratorCoset

variable {G : Type*} [Group G]

def solutions (a : GeneratorCoset G) : Set G := RightSet (listGroup a.generators) a.rep

def interpret (a : Option (GeneratorCoset G)) : CosetAnswer G :=
  a.map fun b => (listGroup b.generators, b.rep)

/-- Add each generator and one translation per nonempty branch. -/
def mergeList (l : List (GeneratorCoset G)) (w : G) : List G :=
  l.flatMap fun a => a.rep * w⁻¹ :: a.generators

theorem length_mergeList (l : List (GeneratorCoset G)) (w : G) :
    (mergeList l w).length = (l.map fun a => a.generators.length).sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [mergeList, List.flatMap_cons, List.length_append, List.length_cons,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    omega

def mergeSuccesses : List (GeneratorCoset G) → Option (GeneratorCoset G)
  | [] => none
  | a :: l => some ⟨mergeList (a :: l) a.rep, a.rep⟩

def merge (l : List (Option (GeneratorCoset G))) : Option (GeneratorCoset G) :=
  mergeSuccesses (l.filterMap id)

/-- This inclusion holds without a promise on the union. -/
theorem subset_mergeList (l : List (GeneratorCoset G)) (w : G) :
    (⋃ a ∈ l, a.solutions) ⊆ RightSet (listGroup (mergeList l w)) w := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
  have hsub : listGroup a.generators ≤ listGroup (mergeList l w) :=
    Subgroup.closure_mono (fun _ hy => List.mem_flatMap.mpr
      ⟨a, ha, List.mem_cons.mpr (Or.inr hy)⟩)
  have hrep : a.rep * w⁻¹ ∈ listGroup (mergeList l w) :=
    Subgroup.subset_closure (List.mem_flatMap.mpr ⟨a, ha, List.mem_cons_self⟩)
  have hx' : x * a.rep⁻¹ ∈ listGroup (mergeList l w) := hsub hxa
  rw [mem_rightSet]
  simpa [← mul_assoc] using (listGroup (mergeList l w)).mul_mem hx' hrep

theorem mergeList_eq (l : List (GeneratorCoset G)) (w : G)
    (hc : TernaryClosed (⋃ a ∈ l, a.solutions)) (hw : w ∈ ⋃ a ∈ l, a.solutions) :
    RightSet (listGroup (mergeList l w)) w = ⋃ a ∈ l, a.solutions := by
  refine Set.Subset.antisymm ?_ (subset_mergeList l w)
  obtain ⟨K, hK⟩ := ternary_is_rightSet hc hw
  have hsub : listGroup (mergeList l w) ≤ K := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp (show x ∈ mergeList l w from hx)
    have he : a.solutions ⊆ RightSet K w := by
      rw [← hK]
      exact fun _ hy => Set.mem_iUnion₂.mpr ⟨a, ha, hy⟩
    have hrep : a.rep ∈ RightSet K w := he (mem_rightSet_self _ _)
    rcases List.mem_cons.mp hxa with rfl | hgen
    · exact hrep
    · rw [rightSet_eq_of_mem hrep] at he
      exact (mul_mem_rightSet _ a.rep K).mp
        (he ((mul_mem_rightSet _ a.rep _).mpr (Subgroup.subset_closure hgen)))
  rw [hK]
  exact fun _ hx => hsub hx

theorem mergeSuccesses_correct (l : List (GeneratorCoset G))
    (hc : TernaryClosed (⋃ a ∈ l, a.solutions)) :
    (interpret (mergeSuccesses l)).solutions = ⋃ a ∈ l, a.solutions := by
  cases l with
  | nil => simp [mergeSuccesses, interpret, CosetAnswer.solutions]
  | cons a l =>
    exact mergeList_eq (a :: l) a.rep hc
      (Set.mem_iUnion₂.mpr ⟨a, List.mem_cons_self, mem_rightSet_self _ _⟩)

theorem filter_successes (l : List (Option (GeneratorCoset G))) :
    (⋃ a ∈ l.filterMap id, a.solutions) = ⋃ b ∈ l, (interpret b).solutions := by
  ext x
  rw [Set.mem_iUnion₂, Set.mem_iUnion₂]
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨b, hb, he⟩ := List.mem_filterMap.mp ha
    change b = some a at he
    subst b
    exact ⟨some a, hb, hx⟩
  · rintro ⟨_ | a, ha, hx⟩
    · exact False.elim hx
    · exact ⟨a, List.mem_filterMap.mpr ⟨some a, ha, rfl⟩, hx⟩

/-- Exact for the empty list, an all-failure list, and any mixture of
failures and successful branches with ternary-closed union. -/
theorem merge_correct (l : List (Option (GeneratorCoset G)))
    (hc : TernaryClosed (⋃ b ∈ l, (interpret b).solutions)) :
    (interpret (merge l)).solutions = ⋃ b ∈ l, (interpret b).solutions := by
  rw [← filter_successes l] at hc ⊢
  exact mergeSuccesses_correct _ hc

variable {H : Type*} [Group H]

/-- Project a generator list and one representative. -/
def project (f : G →* H) (a : GeneratorCoset G) : GeneratorCoset H :=
  ⟨a.generators.map f, f a.rep⟩

theorem project_correct (f : G →* H) (a : GeneratorCoset G) :
    (a.project f).solutions = f '' a.solutions := by
  simp only [solutions, project, listGroup_map, project_coset]

/-- Lift the representative and generators and include the kernel list.
Only the values of `r` on the image of `f` are used. -/
def lift (r : H → G) (s : List G) (a : GeneratorCoset H) : GeneratorCoset G :=
  ⟨a.generators.map r ++ s, r a.rep⟩

theorem lift_correct (f : G →* H) (r : H → G) (s : List G) (a : GeneratorCoset H)
    (hs : listGroup s = f.ker) (hr : ∀ y ∈ Set.range f, f (r y) = y)
    (ha : a.solutions ⊆ Set.range f) :
    (a.lift r s).solutions = f ⁻¹' a.solutions := by
  have hrep := hr a.rep (ha (mem_rightSet_self _ _))
  obtain ⟨_, _, hsub, _⟩ := lift_coset_inside_image f _ _ ha
  have hmap : (a.generators.map r).map f = a.generators := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun x hx =>
      hr x (hsub (Subgroup.subset_closure hx))).trans (List.map_id _)
  simp only [lift, solutions, listGroup_append, hs, ← Subgroup.comap_map_eq, ← listGroup_map,
    hmap, ← lift_coset, hrep]

omit [Group G] [Group H] in
theorem length_lift (r : H → G) (s : List G) (a : GeneratorCoset H) :
    (a.lift r s).generators.length = a.generators.length + s.length := by
  simp [lift]

end GeneratorCoset

end GI
