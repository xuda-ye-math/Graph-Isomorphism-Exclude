module

public import Isomorphism.LogSquared.StackRAM.Install
public import Isomorphism.First.Quartic.Ordinary.ChildTop.Transport
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Register

@[expose] public section

/-!
# Constructing the initial visible frame

The caller supplies the action on the ordered cover generators and the
actual kernel list. The owner key determines the pointwise restrictions.
-/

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

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}


open GI.Quartic.OrdinaryRAM (visiblePacket initialVisible AuxWire Reach)
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame
universe i

theorem Reads.top (hy : Reads Γ y) : TopData Γ (fun t => (y t).F) := hy.carried

theorem Reads.visible (hy : Reads Γ y) :
    Word Γ (fun t => visiblePacket (y t).F) := by
  obtain ⟨hn,_,rel⟩ := cover_data (j := fun t => (y t).j) hy.packet
  have key := hy.key
  have vec := Visible.installed (F := fun t => (y t).F) hn key
    (fun t => (y t).point) hy.gen rel
  exact ChildTop.write hy.top
    ((Fields.frame_word key).append ((Fields.frame_word vec).append hy.packet))

theorem Reads.initial (hy : Reads Γ y) :
    Word Γ (fun t => initialVisible (y t).F) :=
  (Word.bit Γ false).append (((Num.const Γ 16).add hy.packet.length).put.append hy.visible)

end Job

end GI.LogSquared.Wide.Wire
end
