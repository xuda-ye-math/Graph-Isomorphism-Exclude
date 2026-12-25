module

public import Isomorphism.LogSquared.BoardRAM.JointWindow

@[expose] public section

/-! # Decode a merged comparison in the full chart -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

open GI.Quartic.Large.Linear.Jobs.ChartRAM
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM.Quartic.Focus
open GI.RAM.First.Quartic.Inflation.Affine.Principal

open GI.Quartic.OrdinaryRAM.Regular.Rows.Paired (project)

variable (x : Layer) (U : Numbered x.d x.X.s x.X.Q)

abbrev jointGroup (hs : x.jointCommon U = true) := (ShortBoards.panelA x U hs).Pairs (ShortBoards.panelB x)

abbrev jointRead (hs : x.jointCommon U = true) :=
  (thin x).readLeft (x.agrees U hs) (A := Match.side x.q x.initial)
    (B := Match.side x.q x.X.r.second) rfl

abbrev jointRecover (hs : x.jointCommon U = true)
    (z : Option (GeneratorCoset (ShortBoards.jointGroup x U hs))) :=
  (thin x).recover (x.X.C.computed.action x.X.C) x.initial x.X.r.second
    x.X.C.view U x.q (x.agrees U hs) rfl z

namespace Read

variable {x : α → Layer} (h : Control Γ x)
include h

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

variable (hs : ∀ i, (x i).jointCommon (U i) = true)
    (hd : Num Γ (fun i => (x i).d))
    (z : ∀ i, Option (GeneratorCoset (ShortBoards.jointGroup (x i) (U i) (hs i))))
    (hz : Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (ShortBoards.joint (x i) (U i) (hs i)).cover (z i)))
include hd hz

theorem joint_read : Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (Match.board (U i) ((x i).size * (Boards.width (sys (x i)))))
    ((z i).map (GeneratorCoset.project (ShortBoards.jointRead (x i) (U i) (hs i))))) := by
  have hw := (joint_panels h U hu hs hd).readFirst z hz
  exact project (fun i => Match.board (U i) ((x i).size * (Boards.width (sys (x i)))))
    (fun i => ShortBoards.jointRead (x i) (U i) (hs i)) _ z (fun _ => rfl) hw

theorem joint_recover :
    Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (x i).X.cover (ShortBoards.jointRecover (x i) (U i) (hs i) (z i))) := by
  have ha := Replies.saturate (fun i => (x i).X.cover) h.data.degree
    (fun i => (x i).X.C.computed.action (x i).X.C) (fun i => (x i).initial) h.action h.initial
  have hb := boardCoset h U hu (fun i => (x i).fullLeft) ha
  have ht := joint_read h U hu hs hd z hz
  exact Replies.pullAnswer (fun i => (x i).X.cover)
    (fun i => Match.board (U i) ((x i).size * (Boards.width (sys (x i)))))
    (fun i => (x i).X.C.view.faithful) (fun i => Match.board_faithful (U i) _)
    h.data.degree (h.data.topDegree.add (h.size.mul (span h)))
    (fun i => (thin (x i)).image.comp (x i).q) (fun i => (x i).fullLeft)
    (fun i => (z i).map (GeneratorCoset.project (ShortBoards.jointRead (x i) (U i) (hs i))))
    ha hb ht

theorem joint_result :
    Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (x i).X.cover
      ((x i).X.C.packed (ShortBoards.jointRecover (x i) (U i) (hs i) (z i)))) :=
  h.data.packed _ (joint_recover h U hu hs hd z hz)

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
