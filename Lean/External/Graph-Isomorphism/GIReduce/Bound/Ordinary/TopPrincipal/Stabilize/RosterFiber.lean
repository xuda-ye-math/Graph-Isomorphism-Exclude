module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.RosterCycles

@[expose] public section

/-!
# Wreath generators supported on a color class

A nonletter fiber allows every permutation of its positions.
A letter fiber allows precisely even permutations. All local
maps in the generators below are the identity.
-/

namespace GI.Position.Batches.Mixed.Layout

open Equiv Roster

variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    (Y : Layout G X ι) (u : ι) (xs : List X)

def listedFiber : List (Y.fiber u) :=
  (xs.filter fun x => decide (Y.color x = u)).pmap (P := fun x => x ∈ Y.fiber u)
    (fun x h => ⟨x,h⟩)
    (fun _ h => (Y.mem_fiber _ _).mpr (of_decide_eq_true (List.mem_filter.mp h).2))

omit [DecidableEq X] in
theorem listedFiber_le : (Y.listedFiber u xs).length ≤ xs.length := by
  rw [listedFiber,List.length_pmap]
  exact List.length_filter_le _ _

omit [DecidableEq X] in
theorem listedFiber_full (h : ∀ x, x ∈ xs) (x : Y.fiber u) : x ∈ Y.listedFiber u xs :=
  List.mem_pmap.mpr ⟨x.val,List.mem_filter.mpr
    ⟨h _,decide_eq_true ((Y.mem_fiber _ _).mp x.property)⟩,rfl⟩

def evenAt : alternatingGroup (Y.fiber u) →* Y.ambient :=
  ((extend G (Y.fiber u)).comp (alternatingGroup _).subtype).codRestrict _
    (Y.extend_mem (Finset.Subset.refl _))

theorem free_mem (hu : ¬ Y.letter u) (σ : Perm (Y.fiber u)) :
    extend G (Y.fiber u) σ ∈ Y.ambient := by
  refine (Y.ambient_iff _).mpr ⟨Y.extend_color (Finset.Subset.refl _) σ,
    fun _ => Subgroup.one_mem _,?_⟩
  intro j hj
  rw [mask_eq_one _ _,map_one]
  intro x hx
  apply Perm.ofSubtype_apply_of_not_mem
  intro hx'
  have he := ((Y.mem_fiber x j).mp hx).symm.trans ((Y.mem_fiber x u).mp hx')
  exact hu (he ▸ hj)

def freeAt (hu : ¬ Y.letter u) : Perm (Y.fiber u) →* Y.ambient :=
  (extend G (Y.fiber u)).codRestrict _ (Y.free_mem u hu)

def fiberList : List Y.ambient :=
  if hu : Y.letter u then (cycles (Y.listedFiber u xs)).map (Y.evenAt u)
  else (swaps (Y.listedFiber u xs)).map (Y.freeAt u hu)

theorem fiberList_length :
    (Y.fiberList u xs).length ≤ xs.length^3 + xs.length^2 := by
  rw [fiberList]
  split
  · rw [List.length_map,cycles_length]
    exact (Nat.pow_le_pow_left (Y.listedFiber_le u xs) 3).trans (Nat.le_add_right _ _)
  rw [List.length_map,swaps_length]
  exact (Nat.pow_le_pow_left (Y.listedFiber_le u xs) 2).trans (Nat.le_add_left _ _)

theorem extend_mem_list (h : ∀ x, x ∈ xs) (σ : Perm (Y.fiber u))
    (he : Y.letter u → Perm.sign σ = 1) :
    extend G (Y.fiber u) σ ∈ (listGroup (Y.fiberList u xs)).map Y.ambient.subtype := by
  rw [fiberList]
  split
  · rename_i hu
    rw [listGroup_map,cycles_top _ (Y.listedFiber_full u xs h),Subgroup.map_top]
    let g : alternatingGroup (Y.fiber u) := ⟨σ,Perm.mem_alternatingGroup.mpr (he hu)⟩
    exact ⟨Y.evenAt u g,⟨g,rfl⟩,rfl⟩
  rename_i hu
  rw [listGroup_map,swaps_top _ (Y.listedFiber_full u xs h),Subgroup.map_top]
  exact ⟨Y.freeAt u hu σ,⟨σ,rfl⟩,rfl⟩

end GI.Position.Batches.Mixed.Layout
