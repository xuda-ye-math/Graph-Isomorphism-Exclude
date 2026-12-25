module

public import GIReduce.Bound.Layers.Plan
public import GIReduce.Bound.Layers.Compare

@[expose] public section

/-!
# Quotient maps and the exact local kernel lists

A slice carries its own quotient cover on the original permutation
group. The map between two such quotients has the desired layer as
kernel. Equality uses membership in the lower subgroup, and a regular
orbit of the known width lists precisely the kernel.
-/

namespace GI.Faithful.Layer.Slice

open GI.Service GI.Tables.Fixed

variable {d : ℕ} {J : TopBase d} (B U : Slice J)

abbrev cover : Cover (Fin J.degree) where
  group := J.cover.group
  generators := J.cover.generators
  generated := J.cover.generated
  denominator := B.group
  normal := B.normal
  relations := B.gens
  denominator_generated := B.generated

def passage (h : B.group ≤ U.group) : B.cover.denote →* U.cover.denote :=
  B.cover.descend U.cover.project (h.trans U.cover.ker_project.ge)

theorem passage_eq (h : B.group ≤ U.group) (x : J.cover.group) :
    B.passage U h (B.cover.project x) = U.cover.project x := rfl

theorem kernel (h : B.group ≤ U.group) : (B.passage U h).ker = B.factor U := by
  ext y
  obtain ⟨x,rfl⟩ := B.cover.project_surjective y
  rw [MonoidHom.mem_ker,B.passage_eq,← MonoidHom.mem_ker,U.cover.ker_project]
  change x ∈ U.group ↔ B.cover.project x ∈ U.group.map B.cover.project
  change _ ↔ x ∈ (U.group.map B.cover.project).comap B.cover.project
  rw [Subgroup.comap_map_eq,B.cover.ker_project,sup_eq_left.mpr h]

theorem order (h : B.group ≤ U.group) :
    Nat.card (B.passage U h).ker = B.width U := by
  rw [B.kernel U h,B.width_eq U h]

theorem lifts (h : B.group ≤ U.group) :
    listGroup (U.gens.map B.cover.project) = (B.passage U h).ker := by
  rw [listGroup_map,U.generated,B.kernel U h]
  rfl

def generators (h : B.group ≤ U.group) := fullList _ _ (B.lifts U h)

theorem generated_kernel (h : B.group ≤ U.group) : listGroup (B.generators U h) = ⊤ :=
  fullList_eq _ _ _

theorem generator_length (h : B.group ≤ U.group) :
    (B.generators U h).length ≤ J.degree^2 := by
  rw [generators,fullList,liftList_length,List.length_map]
  exact U.length

abbrev eqKernel (h : B.group ≤ U.group) : DecidableEq (B.passage U h).ker :=
  letI := B.membership
  inferInstance

def listing (h : B.group ≤ U.group) : Tables.Subset.Domain (B.passage U h).ker :=
  letI := B.eqKernel U h
  ⟨Numbering.elements (B.generators U h) (B.width U),Numbering.distinct _ _,
    Numbering.complete _ _ (B.generated_kernel U h) (B.order U h)⟩

theorem listing_length (h : B.group ≤ U.group) :
    (B.listing U h).points.length = B.width U := by
  let _ := B.eqKernel U h
  let e := Numbering.lookup _ _ (B.generated_kernel U h) (B.order U h)
  exact (Nat.card_fin _).symm.trans ((Nat.card_congr e.symm).trans (B.order U h))

def enlarge (h : J.cover.denominator ≤ B.group) : TopBase d where
  degree := J.degree
  cover := B.cover
  classBound := by
    let q := J.cover.descend B.cover.project (h.trans B.cover.ker_project.ge)
    apply GammaHat.of_surjective q _ J.classBound
    intro x
    obtain ⟨g,rfl⟩ := B.cover.project_surjective x
    exact ⟨J.cover.project g,rfl⟩
  cyclicLifts := []
  normal := by
    rw [List.map_nil,show listGroup ([] : List B.cover.denote) = ⊥ by simp [listGroup]]
    infer_instance
  cyclic := by
    rw [List.map_nil,show listGroup ([] : List B.cover.denote) = ⊥ by simp [listGroup]]
    infer_instance

end GI.Faithful.Layer.Slice
