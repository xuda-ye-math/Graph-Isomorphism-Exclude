module

public import Isomorphism.LogSquared.SyncRAM.Direct

@[expose] public section

/-! # Replay the empty and unselected chart calls directly -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Joint
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000

open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover GI.Service GI.Height
open GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.ShortRead.Pullback
open VectorEntry
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

open Jobs.AttachRAM (Trial)
open GI.Quartic.OrdinaryRAM (visiblePacket)
open GI.Quartic.Large.Linear.Engine
namespace Basic
variable {x : α → Trial} (h : Trial.Input Γ x)
    (sc : Num Γ (fun i => (Scales.mk (x i).d).P))
include h sc

theorem play_empty (hb : ∀ i, (x i).blank)
    (l : α → Script) (b : ∀ i, GI.Tables.Answer (x i).H)
    (ans : ∀ i, EmptyAnswer (x i) (hb i) (l i) (b i)) :
    Plays Γ l (fun i => GI.RAM.ShortRead.Pullback.reply (x i).H.subtype (b i)) := by
  choose a desc he using ans
  have frame : Word Γ (fun i => visiblePacket ((x i).F (hb i))) :=
    ChildTop.write (h.eraseTop hb) (h.eraseFrame hb)
  have hw := Payload.resume (fun i => erased (x i) (hb i)) h.degree sc h.data.measure frame
    a l desc
  apply Plays.finish hw
  intro β f recv
  apply ((h.reindex f).eraseReturn (fun i => hb (f i)) (fun i => a (f i)) recv).congr
  intro i
  exact congrArg (GI.RAM.ShortRead.Pullback.reply (x (f i)).H.subtype) (he (f i)).symm

theorem play_direct (hn : ∀ i, ¬ (x i).blank)
    (l : α → Script) (b : ∀ i, GI.Tables.Answer (x i).H)
    (ans : ∀ i, DirectAnswer (x i) (hn i) (l i) (b i)) :
    Plays Γ l (fun i => GI.RAM.ShortRead.Pullback.reply (x i).H.subtype (b i)) := by
  choose r solved hb using ans
  have hw := Panel.Frame.relay (h.presentation hn) sc l r solved
  apply Plays.finish hw
  intro β f recv
  apply ((h.reindex f).packed (fun i => r (f i)) recv).congr
  intro i
  exact congrArg (GI.RAM.ShortRead.Pullback.reply (x (f i)).H.subtype) (hb (f i)).symm

end Basic

end GI.LogSquared.Wide.Wire.Payload.Joint
end
