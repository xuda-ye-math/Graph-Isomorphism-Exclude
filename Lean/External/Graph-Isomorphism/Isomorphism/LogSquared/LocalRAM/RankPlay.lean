module

public import Isomorphism.LogSquared.LocalRAM.RankMeaning

@[expose] public section

/-! # Reading the rank decision after both trials -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular
open GI.Height GI.Height.Alignment
open GI.RAM.ShortRead
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Linked.Presented.Side

namespace Rank

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {x : α → Run r}
    (h : Row.LongBasis Γ (fun i => (x i).row))
    (z : ∀ i, (x i).Packet)
    (hz : Word Γ (fun i => (x i).packet (z i)))
include h

variable
    (ports : Ports Γ x)
include hz ports

theorem rank_word
    (hl : Word Γ (fun i => QuarticJoined.reply (x i).target ((x i).L (z i))))
    (hr : Word Γ (fun i => QuarticJoined.reply (x i).target ((x i).V (z i)))) :
    Word Γ (fun i => (x i).wire.tagged ((x i).rank (z i))) := by
  have select := RowTrial.select_word (layout (x := x) h) (fun i => (z i).value)
    (fun i => (x i).L (z i)) (fun i => (x i).V (z i)) hz hl hr
  exact select.congr fun i =>
    (x i).selection (ports.good i) (z i)

theorem round :
    Plays Γ (fun i => (x i).port.log ((x i).round (z i)))
      (fun i => (x i).wire.tagged ((x i).rank (z i))) := by
  have out := RowTrial.tandem (w := fun i => (x i).wire.tagged ((x i).rank (z i)))
    (first ports.main (fun i => (x i).toVisit) ports.tables ports.good ports.visible ports.scale z hz) (second ports.main (fun i => (x i).toVisit) ports.tables ports.good ports.visible ports.scale z hz)
    (fun e hl hr => rank_word (x := fun i => x (e i)) (h.reindex e)
      (fun i => z (e i)) (hz.reindex e) (ports.reindex e) hl hr)
  exact out.congr (fun i => (x i).round_log (z i)) (fun _ => rfl)

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
