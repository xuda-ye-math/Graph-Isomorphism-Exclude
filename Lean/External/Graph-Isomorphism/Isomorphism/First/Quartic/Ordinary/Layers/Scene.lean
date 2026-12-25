module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Layers.Protocol
public import Isomorphism.First.Quartic.Ordinary.Layers.Affine
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Packets

@[expose] public section

/-!
# Visible frames and the upper calls of the two stages

The top action is an additional framed field. The hidden structure
of a frame is used only in proofs of the operations below. Both
copies retain the root measure and the initial degree scale.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α β : Type} {Γ : Formula.Context α} {x : α → Input}

def Input.visible (x : Input) := Codec.nat.put x.m ++ visiblePacket x.F

structure Scene (Γ : Formula.Context α) (x : α → Input) : Prop where
  data : Given Γ x
  top : TopData Γ (fun i => (x i).F)
  scale : Num Γ (fun i => (Scales.mk (x i).d).W)
  work : Num Γ (fun i => Timing.work (x i).d)

theorem Scene.reindex (h : Scene Γ x) (f : β → α) :
    Scene (Γ.reindex f) (fun i => x (f i)) :=
  ⟨h.data.reindex f,h.top.reindex f,h.scale.reindex f,h.work.reindex f⟩

theorem Scene.word (h : Scene Γ x) : Word Γ (fun i => (x i).visible) :=
  h.data.measure.put.append ((Fields.frame_word h.top.write).append h.data.frame)

structure Access (P : Input → Prop) : Prop where
  ops : Operations P
  lower : ∀ {α : Type} {Γ : Formula.Context α} {x : α → Input}, Scene Γ x → (∀ i, P (x i)) →
    Word Γ (fun i => ((x i).F.partSlice (some false)).generatorBits)
  leftover : ∀ {α : Type} {Γ : Formula.Context α} {x : α → Input}, Scene Γ x → (∀ i, P (x i)) →
    Word Γ (fun i => (x i).F.leftover.generatorBits)
  direct : ∀ {α : Type} {Γ : Formula.Context α} {x : α → Input}, Scene Γ x → (∀ i, P (x i)) →
    Word Γ (fun i => visiblePacket (x i).F.direct)
  paired : ∀ {α : Type} {Γ : Formula.Context α} {x : α → Input}, Scene Γ x → (∀ i, P (x i)) →
    ∀ z : ∀ i, GeneratorCoset (x i).F.Fiber, Word Γ (fun i => (x i).packed (z i)) →
    Word Γ (fun i => visiblePacket ((x i).F.paired (z i)))
  double : ∀ {α : Type} {Γ : Formula.Context α} {x : α → Input}, Scene Γ x → (∀ i, P (x i)) →
    ∀ z : ∀ i, GeneratorCoset (x i).F.Fiber, Word Γ (fun i => (x i).packed (z i)) →
    Scene Γ (fun i => (x i).double (z i))

def Ready (P : Input → Prop) (x : Input) := P x ∧ ∀ z, P (x.double z)

namespace Input

variable (x : Input) {k : ℕ}

abbrev Late (k : ℕ) := x.F.LateAnswers x.ht x.hd k

def lateLabel (f : x.Late k) (q : x.F.LateJob x.ht x.hd k) : Bits × Bits :=
  let packet := visibleFormat.visibleLate x.m q
  ((lateArm q).wrap packet.input,packet.reply (f q))

def late (fee : ℕ) (f : x.Late k) : Flow x true where
  fee := fee
  service := x.F.layerAnswers x.ht x.hd f
  trace q := [x.lateLabel f (.layer q)]
  view := x.visible
  rows := fun _ => rfl

end Input

end GI.Quartic.OrdinaryRAM.Regular.Layers
