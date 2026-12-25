module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.RosterBlocks

@[expose] public section

/-!
# Generating the full mixed ambient group

Combine each listed local group at its own position with the
permutation generators on the color class of that position.
The proof factors an arbitrary wreath element into its base
and its outer permutation.
-/

namespace GI.Position.Batches.Mixed.Layout

open Equiv

variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    (Y : Layout G X ι)

theorem single_mem (x : X) (a : Y.locals (Y.color x)) :
    Wreath.singleMap G X x a.val ∈ Y.ambient := by
  refine (Y.ambient_iff _).mpr ⟨fun _ => rfl,?_,?_⟩
  · intro y
    change Pi.mulSingle (M := fun _ => G) x a.val y ∈ Y.locals (Y.color y)
    by_cases he : y = x
    · subst y
      rw [Pi.mulSingle_eq_same]
      exact a.property
    rw [Pi.mulSingle_eq_of_ne he]
    exact Subgroup.one_mem _
  intro i _
  rw [mask_eq_one _ (fun _ _ => rfl),map_one]

def single (x : X) (a : Y.locals (Y.color x)) : Y.ambient :=
  ⟨Wreath.singleMap G X x a.val,Y.single_mem x a⟩

variable (xs : List X) (ls : ∀ x, List (Y.locals (Y.color x)))

def generating :=
  xs.flatMap fun x => (ls x).map (Y.single x) ++ Y.fiberList (Y.color x) xs

variable (h : ∀ x, x ∈ xs) (hf : ∀ x a, a ∈ ls x)

include h hf in
theorem base_mem (g : Y.ambient) :
    Wreath.baseMap G X g.val.base ∈ (listGroup (Y.generating xs ls)).map Y.ambient.subtype := by
  change g.val.base ∈ ((listGroup (Y.generating xs ls)).map Y.ambient.subtype).comap
    (Wreath.baseMap G X)
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro x
  let a : Y.locals (Y.color x) := ⟨_,Y.local_mem g x⟩
  have hm : Y.single x a ∈ Y.generating xs ls :=
    List.mem_flatMap.mpr ⟨x,h x,List.mem_append.mpr
      (Or.inl (List.mem_map.mpr ⟨_,hf x a,rfl⟩))⟩
  exact ⟨Y.single x a,Subgroup.subset_closure hm,rfl⟩

include h hf in
theorem generating_top : listGroup (Y.generating xs ls) = ⊤ := by
  let H := listGroup (Y.generating xs ls)
  have hs (x : X) : listGroup (Y.fiberList (Y.color x) xs) ≤ H := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    exact Subgroup.subset_closure (List.mem_flatMap.mpr
      ⟨x,h x,List.mem_append.mpr (Or.inr hg)⟩)
  apply top_unique
  intro g _
  apply (Subgroup.mem_map_iff_mem Y.ambient.subtype_injective).mp
  change g.val ∈ H.map Y.ambient.subtype
  rw [Wreath.factor g.val]
  exact Subgroup.mul_mem _ (Y.base_mem xs ls h hf g) (Y.block_mem xs h H hs g)

end GI.Position.Batches.Mixed.Layout
