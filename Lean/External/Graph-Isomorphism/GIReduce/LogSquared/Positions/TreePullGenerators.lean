module

public import GIReduce.LogSquared.Positions.TreeQuotient
public import GITheory.Group.Services.Search.Piece

@[expose] public section

/-!
# Generators for a residual image via an explicit retyping of a kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches


open GI.Service
namespace Batch

variable {G H J : Type} [Group G] [Group H] [Group J]
    (K : Subgroup G) (f : H →* G) (π : H →* J)
    (τ : K → H) (s : List G) (hs : listGroup s = K)

def pullList := (fullList K s hs).map τ

theorem pull_group (hf : Function.Injective f) (hτ : ∀ a, f (τ a) = a.val) :
    listGroup (pullList K τ s hs) = K.comap f := by
  have hh : K ≤ f.range := fun a ha => ⟨τ ⟨a,ha⟩,hτ _⟩
  apply Subgroup.map_injective hf
  rw [← listGroup_map,pullList,List.map_map,show f ∘ τ = K.subtype from funext hτ,
    fullList,liftList_map,hs,Subgroup.map_comap_eq,inf_of_le_right hh]

def residualList := (pullList K τ s hs).map π

theorem residual_group (hf : Function.Injective f) (hτ : ∀ a, f (τ a) = a.val) :
    listGroup (residualList K π τ s hs) = residual K f π := by
  rw [residualList,listGroup_map,pull_group K f τ s hs hf hτ,residual]

theorem residual_length : (residualList K π τ s hs).length = s.length := by
  rw [residualList,pullList,List.length_map,List.length_map,fullList,liftList_length]

end Batch

end Mixed
end GI.LogSquared.Positions
end

