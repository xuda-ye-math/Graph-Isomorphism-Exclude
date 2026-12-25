module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.General.Window

@[expose] public section

/-!
# Recovery after the joint comparison

The projecting map is unchanged by merging the rows. Pull the left
board answer through the graph of the saturated first coset.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM.Quartic.Focus
open GI.RAM.First.Quartic.Inflation.Affine.Principal

open GI.Quartic.OrdinaryRAM.Regular.Rows.Paired (project)

namespace Layer

variable (x : Layer) (U : Numbered x.d x.X.s x.X.Q)

abbrev fullLeft := Cover.saturate (x.X.C.computed.action x.X.C) x.initial
abbrev jointGroup (hs : x.jointCommon U = true) := (x.panelA U hs).Pairs x.panelB

abbrev jointRead (hs : x.jointCommon U = true) :=
  x.motion.readLeft (x.agrees U hs) (A := Match.side x.q x.initial)
    (B := Match.side x.q x.X.r.second) rfl

abbrev jointRecover (hs : x.jointCommon U = true)
    (z : Option (GeneratorCoset (x.jointGroup U hs))) :=
  x.motion.recover (x.X.C.computed.action x.X.C) x.initial x.X.r.second
    x.X.C.view U x.q (x.agrees U hs) rfl z

end Layer

namespace Control

variable {α : Type} {Γ : Context α} {x : α → Layer} (h : Control Γ x)
include h

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

omit hu in
theorem initial : Word Γ (fun i => coset (x i).X.cover (x i).initial) := by
  apply (h.data.first.append (Scan.Table.identity h.data.degree)).congr
  intro i
  simp only [coset,Layer.initial,firstCopy,GeneratorCoset.project,Payload.cosetCodec,
    Codec.via,Codec.pair,map_one]

variable (hs : ∀ i, (x i).jointCommon (U i) = true)
    (hd : Num Γ (fun i => (x i).d))
    (z : ∀ i, Option (GeneratorCoset ((x i).jointGroup (U i) (hs i))))
    (hz : Word Γ (fun i => reply ((x i).joint (U i) (hs i)).cover (z i)))
include hd hz

theorem joint_read : Word Γ (fun i => reply (Match.board (U i) ((x i).size * (x i).width))
    ((z i).map (GeneratorCoset.project ((x i).jointRead (U i) (hs i))))) := by
  have hw := (h.joint_panels U hu hs hd).readFirst z hz
  exact project (fun i => Match.board (U i) ((x i).size * (x i).width))
    (fun i => (x i).jointRead (U i) (hs i)) _ z (fun _ => rfl) hw

theorem joint_recover :
    Word Γ (fun i => reply (x i).X.cover ((x i).jointRecover (U i) (hs i) (z i))) := by
  have ha := Replies.saturate (fun i => (x i).X.cover) h.data.degree
    (fun i => (x i).X.C.computed.action (x i).X.C) (fun i => (x i).initial) h.action h.initial
  have hb := h.boardCoset U hu (fun i => (x i).fullLeft) ha
  have ht := h.joint_read U hu hs hd z hz
  exact Replies.pullAnswer (fun i => (x i).X.cover)
    (fun i => Match.board (U i) ((x i).size * (x i).width))
    (fun i => (x i).X.C.view.faithful) (fun i => Match.board_faithful (U i) _)
    h.data.degree (h.data.topDegree.add (h.size.mul h.width))
    (fun i => (x i).motion.image.comp (x i).q) (fun i => (x i).fullLeft)
    (fun i => (z i).map (GeneratorCoset.project ((x i).jointRead (U i) (hs i))))
    ha hb ht

theorem joint_result :
    Word Γ (fun i => reply (x i).X.cover
      ((x i).X.C.packed ((x i).jointRecover (U i) (hs i) (z i)))) :=
  h.data.packed _ (h.joint_recover U hu hs hd z hz)

end Control
end GI.Quartic.Large.Linear.Jobs.ChartRAM
