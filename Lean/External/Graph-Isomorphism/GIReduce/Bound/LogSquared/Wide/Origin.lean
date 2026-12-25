module

public import GIReduce.Bound.LogSquared.Wide.Port
public import GIReduce.Bound.Inflation.Direct
public import GIReduce.Bound.Ordinary.Linear.Single

@[expose] public section

/-!
# A base from a frame and one auxiliary action

The first component uses the original presentation modulo the frame
kernel. The action only has to detect the remaining kernel elements.
It can overlap the first component arbitrarily.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}
open GI.Bound GI.Faithful.Ordinary
namespace Origin
variable {j : Internal d} (F : Frame j) (w : ℕ)
    (ρ : j.cover.group →* Perm s) (he : F.kernel ⊓ ρ.ker = j.cover.denominator)

def topCover : Cover (Fin j.degree) where
  group := j.cover.group
  generators := j.cover.generators
  generated := j.cover.generated
  denominator := F.kernel
  normal := F.normal
  relations := F.generators
  denominator_generated := F.generated

theorem top_class : GammaHat d (topCover F).denote := by
  have h : j.cover.denominator ≤ (topCover F).project.ker := by
    rw [Cover.ker_project]
    exact F.full
  apply GammaHat.of_surjective (j.cover.descend _ h) _ j.classBound
  intro y
  obtain ⟨g,rfl⟩ := (topCover F).project_surjective y
  exact ⟨j.cover.project g,rfl⟩

def top : TopBase (width d w) where
  degree := j.degree
  cover := topCover F
  classBound := (top_class F).increase (width_lower d w)
  cyclicLifts := []
  normal := by
    rw [List.map_nil,show listGroup ([] : List (topCover F).denote) = ⊥ by simp [listGroup]]
    infer_instance
  cyclic := by
    rw [List.map_nil,show listGroup ([] : List (topCover F).denote) = ⊥ by simp [listGroup]]
    infer_instance

theorem index : (top F w).logIndex = F.topLog := by
  have h : (top F w).subgroup = ⊥ := by
    change listGroup (([] : List (topCover F).group).map (topCover F).project) = ⊥
    rw [List.map_nil]
    simp [listGroup]
  rw [TopBase.logIndex,← Subgroup.index_eq_card,h,Subgroup.index_bot]
  rfl

include he in
theorem range_class : GammaHat d ρ.range := by
  have h : j.cover.denominator ≤ ρ.rangeRestrict.ker := by
    rw [← he]
    exact fun _ hx => Subtype.ext (MonoidHom.mem_ker.mp hx.2)
  apply GammaHat.of_surjective (j.cover.descend _ h) _ j.classBound
  intro y
  obtain ⟨g,rfl⟩ := ρ.rangeRestrict_surjective y
  exact ⟨j.cover.project g,rfl⟩

def auxiliary : LocalBase (width d w) where
  degree := s
  group := ρ.range
  classBound := (range_class F ρ he).increase (width_lower d w)
  gens := j.cover.generators.map ρ.rangeRestrict
  generated := by
    rw [listGroup_map,j.cover.generated,Subgroup.map_top_of_surjective _ ρ.rangeRestrict_surjective]

def base : Base d (width d w) j.cover.project where
  J := top F w
  B := auxiliary F w ρ he
  top := top_class F
  localBound := range_class F ρ he
  embed := (MonoidHom.id _).prod ρ.rangeRestrict
  kernel := by
    rw [Cover.ker_project,← he]
    ext x
    change x ∈ F.kernel ∧ x ∈ ρ.ker ↔ ((topCover F).project x,ρ.rangeRestrict x) = (1,1)
    rw [Prod.mk.injEq]
    have ht (y : (topCover F).group) : y ∈ (topCover F).denominator ↔ (topCover F).project y = 1 := by
      rw [← MonoidHom.mem_ker,Cover.ker_project]
    exact and_congr (ht x) ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

end Origin
end GI.LogSquared.Wide
