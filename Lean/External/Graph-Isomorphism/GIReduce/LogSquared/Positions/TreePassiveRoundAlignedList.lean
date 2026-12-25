module

public import GIReduce.LogSquared.Positions.TreePassiveRoundBridgeDomain

@[expose] public section

/-!
# Pair old generators with one small position at a time, including the fibre over one
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service Function
variable {B G Q X Y : Type} [Group B] [Group G] [Group Q] (π : B →* Q) (η : G →* Q)

variable [DecidableEq Q] (s : List B) (u : List G)

def alignedList : List (B × G) :=
  ((1 :: s) ×ˢ u).filter fun x => π x.1 = η x.2

theorem aligned_iff (b : B) (g : G) :
    (b,g) ∈ alignedList π η s u ↔ (b = 1 ∨ b ∈ s) ∧ g ∈ u ∧ π b = η g := by
  simp only [alignedList,List.mem_filter,List.mem_product,List.mem_cons,
    decide_eq_true_eq,and_assoc]

theorem aligned_size : (alignedList π η s u).length ≤ (s.length+1)*u.length :=
  (List.length_filter_le _ _).trans_eq (by rw [List.length_product,List.length_cons])

theorem aligned_top (all : ∀ g, g ∈ u) (e : (listGroup s).map π = η.range) :
    listGroup ((alignedList π η s u).map Prod.snd) = ⊤ := by
  let A := listGroup ((alignedList π η s u).map Prod.snd)
  have put (b : B) (g : G) (hb : b = 1 ∨ b ∈ s) (h : π b = η g) : g ∈ A :=
    Subgroup.subset_closure (show g ∈ (alignedList π η s u).map Prod.snd from
      List.mem_map.mpr ⟨(b,g),(aligned_iff π η s u b g).mpr ⟨hb,all g,h⟩,rfl⟩)
  have hk : η.ker ≤ A := fun g hg => put 1 g (.inl rfl)
    ((map_one π).trans (MonoidHom.mem_ker.mp hg).symm)
  have onto : A.map η = (⊤ : Subgroup G).map η := by
    refine le_antisymm (Subgroup.map_mono le_top) ?_
    rw [Subgroup.map_top,← e,Subgroup.map_le_iff_le_comap,listGroup]
    apply (Subgroup.closure_le _).mpr
    intro b hb
    have hb' : π b ∈ η.range := e ▸ Subgroup.mem_map_of_mem π
      (show b ∈ listGroup s from Subgroup.subset_closure hb)
    obtain ⟨g,hg⟩ := hb'
    exact Subgroup.mem_map_of_mem η (put b g (.inr hb) hg.symm) |>
      fun h => show π b ∈ A.map η from hg ▸ h
  have h := generated_by_image_kernel η le_top onto
  rwa [top_inf_eq,sup_eq_left.mpr hk] at h

end Passive

end Mixed
end GI.LogSquared.Positions
end

