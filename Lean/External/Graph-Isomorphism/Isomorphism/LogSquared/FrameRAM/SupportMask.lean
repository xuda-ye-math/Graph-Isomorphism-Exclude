module

public import Isomorphism.LogSquared.FrameRAM.KernelMask
public import GIMachine.Quartic.Affine.Labels.Radix

@[expose] public section

/-! # Encode a small support by an ordered tuple with a padding symbol -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Support
open GI.Vector.Coordinates.Decompose.Effective
variable {X : Type} [DecidableEq X] (l : List X) {k : ℕ}

def mask (v : Fin k → Fin (l.length+1)) :=
  (Finset.univ.filter (fun j : Fin l.length => ∃ i, v i = j.castSucc)).image l.get

theorem small (v : Fin k → Fin (l.length+1)) : (mask l v).card ≤ k := by
  let d := Finset.univ.filter (fun j : Fin l.length => ∃ i, v i = j.castSucc)
  have h : d.image Fin.castSucc ⊆ Finset.univ.image v := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  refine Finset.card_image_le.trans ?_
  change d.card ≤ k
  rw [← Finset.card_image_of_injective d (Fin.castSucc_injective _)]
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))

theorem member (v : Fin k → Fin (l.length+1)) (h : l.Nodup) (j : Fin l.length) :
    l.get j ∈ mask l v ↔ ∃ i, (v i).val = j.val := by
  rw [mask,Finset.mem_image]
  constructor
  · rintro ⟨r,hr,e⟩
    obtain rfl := h.get_inj_iff.mp e
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hr).2
    exact ⟨i,congrArg Fin.val hi⟩
  rintro ⟨i,hi⟩
  exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,Fin.ext hi⟩,rfl⟩

end Support

end GI.LogSquared.FrameRAM
end
