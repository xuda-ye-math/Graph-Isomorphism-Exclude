module

public import Isomorphism.LogSquared.RawRAM.Play
public import Isomorphism.LogSquared.RawRAM.Send
public import Isomorphism.LogSquared.StairRAM.Endpoint
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Packet
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Advance
public import Isomorphism.Quartic.Affine.Entry.Result

@[expose] public section

/-! # Input data for traversal at the squared-logarithm threshold -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.Large.Linear GI.Faithful.Layer
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Section Cursor)
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

structure Base (Γ : Formula.Context α) (x : α → StageInput) (extra : α → Bits) : Prop where
  data : Given Γ x
  top : TopData Γ (fun i => (x i).F)
  scale : Num Γ (fun i => (Scales.mk (x i).d).P)
  saved : Word Γ extra

variable {x : α → StageInput} {extra : α → Bits} (h : Base Γ x extra)

namespace Base

include h

theorem weaken {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Base Δ (fun i => x (e i)) (fun i => extra (e i)) :=
  ⟨⟨h.data.degree.weaken inc,h.data.measure.weaken inc,h.data.frame.weaken inc⟩,
    h.top.pull e inc.port inc.value,h.scale.weaken inc,h.saved.weaken inc⟩

theorem reindex {β : Type} (e : β → α) :
    Base (Γ.reindex e) (fun i => x (e i)) (fun i => extra (e i)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem engine : Engine.Given Γ (fun i => (x i).sample) .logSquared :=
  GI.LogSquared.Wide.Wire.Scan.given _ h.data.degree h.data.payload h.scale

theorem size : Num Γ (fun i => (x i).sample.t.measure) :=
  (Num.const _ 16).add (Engine.single_packet (x := fun i => (x i).sample) h.engine.payload).length

end Base

end GI.LogSquared.Feedback.RawPlay
end
