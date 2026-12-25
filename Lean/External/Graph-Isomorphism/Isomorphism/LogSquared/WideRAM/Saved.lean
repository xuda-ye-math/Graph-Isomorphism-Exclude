module

public import Isomorphism.LogSquared.WideRAM.Common

@[expose] public section

/-! # Recover branch inputs after suspension from a single word -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job


open GI.RAM.Quartic.Aligned.Common

def saved (y : Job) :=
  Driver.frame (top y.F) ++ (Driver.frame (FrameTable.Promotion.key y.F.owner) ++
    (Driver.frame ((Codec.permutation y.j.degree).list.put (FrameTable.roots y.F)) ++
      y.j.payload.encode))

variable {y : α → Job}

theorem Reads.savedWord (h : Reads Γ y) : Word Γ (fun i => (y i).saved) :=
  (Fields.frame_word h.carried.write).append ((Fields.frame_word h.key).append
    ((Fields.frame_word h.gen).append h.packet))

theorem read_saved (hp : Num Γ (fun i => (Scales.mk (y i).d).P))
    (hd : Num Γ (fun i => (y i).d)) (h : Word Γ (fun i => (y i).saved)) :
    Reads Γ y := by
  unfold saved at h
  obtain ⟨t,u⟩ := Fields.split h
  obtain ⟨k,u⟩ := Fields.split u
  obtain ⟨g,p⟩ := Fields.split u
  exact ⟨hp,hd,p,k,g,TopData.read t⟩


end Job

end GI.LogSquared.Wide.Wire
end
