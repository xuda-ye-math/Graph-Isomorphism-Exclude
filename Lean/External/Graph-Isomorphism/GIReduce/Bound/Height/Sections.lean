module

public import GIReduce.Bound.Height.Lattice

@[expose] public section

/-!
# The groups denoted by the assembled sections

The common denominator is removed once. The resulting image is
the direct product of the local groups, even though the preimage
in the permutation cover need not itself be a direct product.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height Subgroup Function

variable {d : ℕ} {j : Internal d} (F : Frame j)
    (A : ∀ i, Subgroup (F.Part i))

def coordinates : F.family A →* (∀ i, A i) :=
  MonoidHom.pi fun i =>
    ((F.localMap i).comp (F.family A).subtype).codRestrict (A i)
      (fun x => (F.family_iff A _).mp x.property i)

theorem coordinates_onto : Surjective (F.coordinates A) := by
  intro y
  obtain ⟨x,hx⟩ := F.components_surjective (fun i => (y i).val)
  have h (i) : F.localMap i x = (y i).val := congrFun hx i
  have hmem : x ∈ F.family A :=
    (F.family_iff A _).mpr fun i => (h i).symm ▸ (y i).property
  exact ⟨⟨x,hmem⟩,funext fun i => Subtype.ext (h i)⟩

theorem coordinates_kernel :
    (F.project.subgroupMap (F.family A)).ker = (F.coordinates A).ker := by
  ext x
  rw [Subgroup.ker_subgroupMap,F.ker_eq,Subgroup.mem_subgroupOf,
    MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact ⟨fun h => funext fun i => Subtype.ext (congrFun h i),
    fun h => funext fun i => congrArg Subtype.val (congrFun h i)⟩

noncomputable def familyProduct : (F.family A).map F.project ≃* (∀ i, A i) :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (F.project.subgroupMap_surjective _)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (F.coordinates_kernel A)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (F.coordinates_onto A)))

noncomputable def bundleProduct :
    (F.bundle A).map j.cover.project ≃* (∀ i, A i) :=
  (MulEquiv.subgroupCongr (Subgroup.map_map _ _ _)).trans (F.familyProduct A)

noncomputable def partProduct (b : Option Bool) :
    (F.partSlice b).group.map j.cover.project ≃* (∀ i, part (F.Part i) b) :=
  (MulEquiv.subgroupCongr (congrArg (Subgroup.map j.cover.project)
    (F.partSlice_eq b))).trans (F.bundleProduct _)

noncomputable def terminalProduct :
    F.witnessSlice.group.map j.cover.project ≃* (∀ i, GI.Height.terminal (F.Part i)) :=
  (MulEquiv.subgroupCongr (congrArg (Subgroup.map j.cover.project)
    F.witnessSlice_eq)).trans (F.bundleProduct _)

theorem perfect_pi {I : Type} [Finite I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Group.IsPerfect (T i)] : Group.IsPerfect (∀ i, T i) := by
  classical
  have he : (Group.Abelianization.of : (∀ i, T i) →* _) = 1 := by
    apply MonoidHom.pi_ext
    intro i t
    apply MonoidHom.mem_ker.mp
    rw [Group.Abelianization.ker_of]
    exact Subgroup.map_derivedSeries_le_derivedSeries (MonoidHom.mulSingle T i) 1
      ⟨t,Group.IsPerfect.mem_commutator,rfl⟩
  rw [Group.isPerfect_def,← Group.Abelianization.ker_of,he,MonoidHom.ker_one]

theorem part_perfect (b : Bool) :
    Group.IsPerfect ((F.partSlice (some b)).group.map j.cover.project) := by
  have : Group.IsPerfect (∀ i, part (F.Part i) (some b)) := perfect_pi
  let e := (F.partProduct (some b)).symm
  exact Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective

theorem part_abelian : IsMulCommutative ((F.partSlice none).group.map j.cover.project) :=
  (F.partProduct none).symm.surjective.isMulCommutative

end GI.Faithful.Ordinary.Frame
