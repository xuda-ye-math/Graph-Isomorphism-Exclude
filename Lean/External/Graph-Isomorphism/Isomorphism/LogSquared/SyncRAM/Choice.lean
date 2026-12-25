module

public import Isomorphism.LogSquared.SyncRAM.Direct

@[expose] public section

/-! # The selected synchronized script starts with the original normalized test -/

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

structure Choice (h : Host e) (_main : GI.CFSG) where
  y : Scene h
  b : Budget h
  hn : ¬ y.x.blank
  hs : y.C.selected = true

variable {h : Host e} {main : GI.CFSG}
namespace Choice
variable (u : Choice h main)

abbrev x := u.y.x.setting u.hn
abbrev double := u.y.pair u.hn u.hs
abbrev t := u.double.center
abbrev TestAt := GeneralCenters.Step u.x.H
abbrev Result := GI.Tables.Answer u.x.H
abbrev Pair := u.double.Pair
abbrev Program := GI.Query (@GI.Abelian.Preliminary.Stage.Reply u.x.H u.x.H (u.x.H × u.x.H)) u.Result
abbrev transcript : u.Program := GeneralCenters.script u.x.C u.x.B u.x.simple
abbrev beginTest := GeneralCenters.first u.x.C u.x.simple
abbrev start := u.y.first main (u.y.rows u.hn) u.hs
abbrev front := h.port.log u.start.body
abbrev handlers := u.y.plan main u.b u.hn u.hs
abbrev piece (z : u.TestAt) := u.handlers.piece z
abbrev records (z : u.TestAt) (l : Script) :=
  Local.Reports h.W h.P h.f (u.piece z) l
abbrev value (z : u.TestAt) := (u.piece z).body.run h.f
abbrev tests (q : u.Program) := q.requests u.value
abbrev raw (q : u.Program) := q.run u.value
abbrev output (q : u.Program) := GI.RAM.ShortRead.Pullback.reply u.x.H.subtype (u.raw q)
abbrev packed := u.x.C.packed (u.raw u.transcript)
abbrev response := GI.RAM.ShortRead.Pullback.reply u.x.H.subtype u.packed

theorem match_call (z : Test u.x.H) :
    u.records (.matching z) u.front ∧ u.value (.matching z) = h.port.output u.start.body := by
  refine ⟨?_,rfl⟩
  change Local.Capture h.W h.P h.f u.y.node u.start.body (u.start.visits h.f) _
  erw [Stages.no_matching u.y.go u.start trivial h.f]
  exact Local.Capture.external _

end Choice

end GI.LogSquared.Wide.Wire.Payload.Joint
end
