module

public import Isomorphism.LogSquared.LocalRAM.SweepPacket

@[expose] public section

/-! # Both side tests on the same reached packet -/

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

variable {e : ℕ} {α : Type} {Γ : Formula.Context α} (main : GI.CFSG)
    (x : α → Visit e)
    (tables : TablesPlay Γ (fun i => (x i).port))
    (ok : ∀ i q, Wide.valid q ((x i).port.f q))
    (h : Visible Γ (fun i => (x i).row))
    (scale : Num Γ (fun i => (Scales.mk (x i).y.d).P))
include tables ok h scale

variable (z : ∀ i, (x i).Packet)
    (hz : Word Γ (fun i => (x i).packet (z i)))
include hz

theorem first :
    Plays Γ (fun i => (x i).port.log ((x i).left main (z i)))
      (fun i => QuarticJoined.reply (x i).target
        ((x i).port.output ((x i).left main (z i)))) := by
  have d := h.longBasis main scale
  have obs : Observation Γ (fun i => (x i).row.original true) :=
    ⟨h.source true,h.screen.top,fun i => (h.screen.valid i).2⟩
  exact Half.trial (b := fun i => (x i).first main) ⟨obs,d.left⟩
    (fun i => (z i).C) (fun i => (z i).left) (common (x := x) d z hz)
    main tables ok (fun i => (z i).value.rep.1) (representatives (x := x) d z hz).1
    (fun i => (x i).target) (fun i => (z i).value.rep) (packetData (x := x) d z hz).2
    (fun i => (x i).π (z i)) (targetColumn (x := x) d z hz)
    (fun i => Joined.first main (x i).address (x i).entry (x i).R ((x i).ord main)
      ((x i).s.contains (x i).w) (x i).A (x i).B ((x i).s.left_aligned (x i).w) (z i))

theorem second :
    Plays Γ (fun i => (x i).port.log ((x i).right main (z i)))
      (fun i => QuarticJoined.reply (x i).target
        ((x i).port.output ((x i).right main (z i)))) := by
  have d := h.longBasis main scale
  have obs : Observation Γ (fun i => (x i).row.original true) :=
    ⟨h.source true,h.screen.top,fun i => (h.screen.valid i).2⟩
  exact Half.trial (b := fun i => (x i).second main) ⟨obs,d.right⟩
    (fun i => (z i).C) (fun i => (z i).right) (common (x := x) d z hz)
    main tables ok (fun i => (z i).value.rep.2) (representatives (x := x) d z hz).2
    (fun i => (x i).target) (fun i => (z i).value.rep) (packetData (x := x) d z hz).2
    (fun i => (x i).π (z i)) (targetColumn (x := x) d z hz)
    (fun i => Joined.second main (x i).address (x i).entry (x i).R ((x i).ord main)
      ((x i).s.contains (x i).w) (x i).A (x i).B ((x i).s.right_aligned (x i).w) (z i))

end GI.LogSquared.Wide.Wire.Sweep
end
