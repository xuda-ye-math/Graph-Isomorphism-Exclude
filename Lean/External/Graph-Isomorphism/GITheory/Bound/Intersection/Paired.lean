module

public import GITheory.Bound.Intersection.Pullback

@[expose] public section

/-!
# I4. A correlated projection and a single diagonal

The first projected intersection is lifted back to two copies of the
original cover. Both restricted kernels are restored. The second test lives
in a square but its input still records the simultaneous pair of lifts.
-/

namespace GI.Faithful.Paired

variable {G H P : Type*} [Group G] [Group H] [Group P]
    (f : G →* H) (g : G →* P) (S T : GeneratorCoset G)

def firstTarget : Set H := (S.project f).solutions ∩ (T.project f).solutions

theorem first_image :
    (f.comp (MonoidHom.fst G G)) '' pairedSet f S.solutions T.solutions =
      firstTarget f S T := by
  rw [paired_projection, firstTarget, GeneratorCoset.project_correct, GeneratorCoset.project_correct]

theorem failed_first (he : firstTarget f S T = ∅) : S.solutions ∩ T.solutions = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hm : f x ∈ firstTarget f S T := by
    rw [← first_image]
    exact ⟨(x, x), ⟨hx.1, hx.2, rfl⟩, rfl⟩
  rw [he] at hm
  exact hm

variable (a : Lifts f (listGroup S.generators)) (b : Lifts f (listGroup T.generators))

def liftPair (z : GeneratorCoset H) : GeneratorCoset (G × G) where
  generators := z.generators.map (fun x => (a.pick x, b.pick x)) ++
    productGenerators a.kernel b.kernel
  rep := (a.representative S.rep z.rep, b.representative T.rep z.rep)

theorem liftPair_exact {z : GeneratorCoset H} (hz : z.solutions = firstTarget f S T) :
    (liftPair f S T a b z).solutions = pairedSet f S.solutions T.solutions := by
  have he : RightSet (listGroup z.generators) z.rep =
      RightSet ((listGroup S.generators).map f) (f S.rep) ∩
      RightSet ((listGroup T.generators).map f) (f T.rep) := by
    simpa only [firstTarget, GeneratorCoset.solutions, GeneratorCoset.project, listGroup_map] using hz
  have hw := he ▸ mem_rightSet_self (listGroup z.generators) z.rep
  have hgroup := ((rightSet_eq_iff _ _ _ _).mp
    (he.trans (rightSet_inter _ _ _ _ _ hw))).1
  have hl : listGroup z.generators ≤ (listGroup S.generators).map f :=
    hgroup.le.trans inf_le_left
  have hr : listGroup z.generators ≤ (listGroup T.generators).map f :=
    hgroup.le.trans inf_le_right
  let s := z.generators.map (fun x => (a.pick x, b.pick x))
  have hs : ∀ p ∈ s, p ∈ pairedSubgroup f (listGroup S.generators) (listGroup T.generators) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    have hm : x ∈ listGroup z.generators := Subgroup.subset_closure hx
    exact ⟨⟨a.inside _ (hl hm), b.inside _ (hr hm)⟩,
      (a.maps _ (hl hm)).trans (b.maps _ (hr hm)).symm⟩
  have hproj : listGroup (s.map (f.comp (MonoidHom.fst G G))) =
      (listGroup S.generators).map f ⊓ (listGroup T.generators).map f := by
    have heq : s.map (f.comp (MonoidHom.fst G G)) = (z.generators.map a.pick).map f := by
      rw [List.map_map, List.map_map]
      rfl
    rw [heq, a.pick_map _ hl, hgroup]
  have hgen := pairedSubgroup_generators f _ _ s _ _ hs hproj a.kernel_eq b.kernel_eq
  have hrep : (liftPair f S T a b z).rep ∈ pairedSet f S.solutions T.solutions :=
    ⟨a.representative_mem hw.1, b.representative_mem hw.2,
      (a.representative_maps hw.1).trans (b.representative_maps hw.2).symm⟩
  exact (congrArg (fun K => RightSet K (liftPair f S T a b z).rep) hgen).trans
    (paired_coset f _ _ _ _ _ hrep).symm

/-- The diagonal is represented by synchronized copies of the generators. -/
def diagonalCoset (gens : List P) : GeneratorCoset (P × P) :=
  ⟨gens.map ((MonoidHom.id P).prod (MonoidHom.id P)), 1⟩

theorem diagonalCoset_exact {gens : List P} (h : listGroup gens = ⊤) :
    (diagonalCoset gens).solutions = (diagonal P : Set (P × P)) := by
  rw [diagonalCoset, GeneratorCoset.solutions, listGroup_map, h, Subgroup.map_top]
  ext p
  rw [mem_rightSet, inv_one, mul_one, MonoidHom.mem_range]
  change _ ↔ p.1 = p.2
  exact ⟨fun ⟨x, he⟩ => he ▸ rfl, fun he => ⟨p.1, Prod.ext rfl he⟩⟩

/-- After pulling the diagonal answer back within its input coset, either
coordinate now gives a solution of the original intersection. -/
def finish (p : GeneratorCoset (G × G))
    (r : Lifts (g.prodMap g) (listGroup p.generators))
    (ans : Option (GeneratorCoset (P × P))) : Option (GeneratorCoset G) :=
  (r.pullAnswer p.rep ans).map (GeneratorCoset.project (MonoidHom.fst G G))

theorem finish_exact (hf : Function.Injective (f.prod g))
    (p : GeneratorCoset (G × G)) (hp : p.solutions = pairedSet f S.solutions T.solutions)
    (r : Lifts (g.prodMap g) (listGroup p.generators))
    (ans : Option (GeneratorCoset (P × P))) {gens : List P} (hg : listGroup gens = ⊤)
    (ha : (GeneratorCoset.interpret ans).solutions =
      (p.project (g.prodMap g)).solutions ∩ (diagonalCoset gens).solutions) :
    (GeneratorCoset.interpret (finish g p r ans)).solutions = S.solutions ∩ T.solutions := by
  rw [GeneratorCoset.project_correct, diagonalCoset_exact hg] at ha
  have hsub : (GeneratorCoset.interpret ans).solutions ⊆ (g.prodMap g) '' p.solutions :=
    ha ▸ Set.inter_subset_left
  have hr := r.pullAnswer_exact p.rep ans hsub
  change _ = p.solutions ∩ _ at hr
  rw [hp] at ha hr
  rw [← product_inter f g hf S.solutions T.solutions _ ha, ← hr, finish]
  cases r.pullAnswer p.rep ans with
  | none => exact (Set.image_empty _).symm
  | some a => exact a.project_correct _

end GI.Faithful.Paired
