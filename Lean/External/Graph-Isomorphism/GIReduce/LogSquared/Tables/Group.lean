module

public import GIReduce.LogSquared.Tables.Allowed
public import GITheory.Bound.Cyclic.Wreath

@[expose] public section

/-!
# Wreath covers with a prescribed top

Only the actual permutation group on the blocks is tested for the
section bound. In particular the number of blocks need not be at most d.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables

variable {G L : Type} [Group G] [Group L] {q d k s : ℕ}
    (W : Subgroup (Equiv.Perm (Fin q)))

def projectTop (G : Type) [Group G] : outerGroup G W →* W :=
  ((Wreath.projection G (Fin q)).comp (outerGroup G W).subtype).codRestrict W
    fun x => x.property

theorem outer_class (hG : GammaHat d G) (hW : GammaHat d W) :
    GammaHat d (outerGroup G W) := by
  apply GammaHat.extension (projectTop W G) _ hW
  let j := (outerGroup G W).subtype.comp (projectTop W G).ker.subtype
  have hi : Function.Injective j :=
    (outerGroup G W).subtype_injective.comp (projectTop W G).ker.subtype_injective
  let f := j.codRestrict (Wreath.projection G (Fin q)).ker
    (fun x => congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))
  apply GammaHat.of_injective f (fun _ _ e => hi (congrArg (fun z : (Wreath.projection G (Fin q)).ker => z.val) e))
  exact GammaHat.of_injective (Wreath.onKernel G (Fin q)) Wreath.onKernel_bijective.1
    (GammaHat.pi (A := fun _ : Fin q => G) (fun _ => hG))

def collapse (μ : G →* L) : outerGroup G W →* outerGroup L W :=
  ((Wreath.map (Fin q) μ).comp (outerGroup G W).subtype).codRestrict _ fun x => x.property

theorem ker_le (μ : G →* L) : (Wreath.map (Fin q) μ).ker ≤ outerGroup G W := by
  intro x hx
  change x.outer ∈ W
  rw [((Wreath.map_kernel _ _).mp hx).2]
  exact W.one_mem

theorem collapse_ker (μ : G →* L) :
    (collapse W μ).ker = (Wreath.map (Fin q) μ).ker.comap (outerGroup G W).subtype := by
  ext x
  exact ⟨fun h => congrArg Subtype.val (MonoidHom.mem_ker.mp h),
    fun h => MonoidHom.mem_ker.mpr (Subtype.ext h)⟩

def generators (xs : List G) (l : List (Equiv.Perm (Fin q))) :=
  Wreath.kerGenerators q xs ++ l.map (Wreath.blockMap G _)

theorem generators_eq {xs : List G} (hx : listGroup xs = ⊤)
    {l : List (Equiv.Perm (Fin q))} (hl : ∀ π, π ∈ l ↔ π ∈ W) :
    listGroup (generators xs l) = outerGroup G W := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    intro z hz
    rcases List.mem_append.mp (show z ∈ generators xs l from hz) with hb | ht
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      exact W.one_mem
    obtain ⟨π,hπ,rfl⟩ := List.mem_map.mp ht
    exact (hl _).mp hπ
  intro z hz
  let K := listGroup (generators xs l)
  rw [Wreath.factor z]
  apply K.mul_mem
  · change z.base ∈ K.comap (Wreath.baseMap G _)
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    have hi : listGroup xs ≤ K.comap (Wreath.singleMap G _ i) := by
      refine (Subgroup.closure_le _).mpr ?_
      intro x h
      exact Subgroup.subset_closure (List.mem_append.mpr (Or.inl
        (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨x,h,rfl⟩⟩)))
    exact hi (hx.symm ▸ Subgroup.mem_top _)
  exact Subgroup.subset_closure (List.mem_append.mpr (Or.inr
    (List.mem_map.mpr ⟨z.outer,(hl _).mpr hz,rfl⟩)))

end GI.LogSquared.Star
