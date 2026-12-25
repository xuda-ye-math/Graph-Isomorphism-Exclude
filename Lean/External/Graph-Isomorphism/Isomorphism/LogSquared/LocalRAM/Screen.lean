module

public import Isomorphism.LogSquared.LocalRAM.Branches
public import Isomorphism.First.Quartic.Ordinary.Layers.Access
public import Isomorphism.First.Quartic.Ordinary.Layers.Height

@[expose] public section

/-!
# Visible stage data without a large enumeration register

An ordinary input supplies only the root measure and the visible
frame. Its degree comes from the original context. Positive mass
and the pointwise condition are properties of reached frames.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Feedback.Pass

open GI.Quartic.OrdinaryRAM
open GI.RAM GI.RAM.Formula GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α β : Type} {Γ : Formula.Context α} {x : α → StageInput} {b : Bool}

open GI.Faithful

structure Screen (Γ : Formula.Context α) (x : α → StageInput) : Prop where
  data : Given Γ x
  top : TopData Γ (fun i => (x i).F)
  valid : ∀ i, eligible (x i)

namespace Screen

variable (h : Screen Γ x)

theorem parse (hd : Num Γ (fun i => (x i).d))
    (hw : Word Γ (fun i => Codec.nat.put (x i).m ++ visiblePacket (x i).F))
    (hm : ∀ i, 0 < (x i).F.taskMass) (hp : ∀ i, FrameTable.Pointwise (x i).F) :
    Screen Γ x := by
  obtain ⟨hx,ht⟩ := ChildTop.parse (x := x) hd hw
  exact ⟨hx,ht,fun i => (eligible_both (x i) (hm i) (hp i)).1⟩

include h

theorem reindex (k : β → α) : Screen (Γ.reindex k) (fun i => x (k i)) :=
  ⟨h.data.reindex k,h.top.reindex k,fun i => h.valid (k i)⟩

theorem lower : Word Γ (fun i => ((x i).F.partSlice (some false)).generatorBits) :=
  Visible.partSlice h.data (fun i => (h.valid i).1) (fun i => (h.valid i).2)
    heightOperations (some false)

theorem leftover : Word Γ (fun i => (x i).F.leftover.generatorBits) :=
  Visible.leftover h.data (fun i => (h.valid i).1) (fun i => (h.valid i).2) heightOperations

theorem direct : Word Γ (fun i => visiblePacket (x i).F.direct) :=
  ChildTop.write (ChildTop.direct h.data h.top)
    (Visible.direct h.data (fun i => (h.valid i).1) (fun i => (h.valid i).2)
      (Visible.witnessSlice h.data (fun i => (h.valid i).1) (fun i => (h.valid i).2) heightOperations))

theorem paired (z : ∀ i, GeneratorCoset (x i).F.Fiber)
    (hz : Word Γ (fun i => (x i).packed (z i))) :
    Word Γ (fun i => visiblePacket ((x i).F.paired (z i))) :=
  ChildTop.write (ChildTop.paired h.data h.top (fun i => (h.valid i).1) z)
    (Visible.paired h.data (fun i => (h.valid i).1) (fun i => (h.valid i).2)
      (Visible.witnessSlice h.data (fun i => (h.valid i).1) (fun i => (h.valid i).2) heightOperations)
      z hz)

theorem double (hm : ∀ i, 0 < (x i).F.taskMass) (z : ∀ i, GeneratorCoset (x i).F.Fiber)
    (hz : Word Γ (fun i => (x i).packed (z i))) :
    Screen Γ (fun i => (x i).double (z i)) :=
  ⟨Visible.doubled h.data (fun i => (h.valid i).1) (fun i => (h.valid i).2) z hz,
   ChildTop.original h.data h.top (fun i => (h.valid i).1) z,
   fun i => (eligible_both (x i) (hm i) (h.valid i).2).2 (z i)⟩

end Screen

end GI.LogSquared.Feedback.Pass
end
