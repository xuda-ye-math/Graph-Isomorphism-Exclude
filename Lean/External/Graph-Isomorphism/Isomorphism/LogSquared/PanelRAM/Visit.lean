module

public import Isomorphism.LogSquared.PanelRAM.Location

@[expose] public section

/-! # A first comparison followed by ordinary and central tests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Panel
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
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

structure Visit (h : Host e) (main : GI.CFSG) where
  y : Location h
  a : ℕ
  work : ℕ
  calls : ℕ
  budget : Track.returnCost h.x.j e a + h.fee + h.fee ≤ work
  one : 1 ≤ calls
  first : y.Start work calls y.first

variable {h : Host e} {main : GI.CFSG}
namespace Visit
variable (z : Visit h main)

abbrev t := Stages.continueChart z.y.cut z.y.B z.y.data.generated z.y.gamma z.y.L z.y.geometry
    z.y.hw z.y.moves z.y.uniform main z.y.adm z.y.pos z.y.go h.U.reserve h.x.hd z.y.reach
    z.y.label (gate := z.y.gate) z.a h.fee z.y.r z.y.M z.y.full z.budget z.one z.first

abbrev value (s : z.y.TestAt) := (z.t.piece s).body.run h.f
abbrev Traced (s : z.y.TestAt) (l : Script) := Local.Reports h.W h.P h.f (z.t.piece s) l
abbrev answers := GI.Tables.Answer z.y.H
abbrev Program := GI.Query (@GI.Abelian.Preliminary.Stage.Reply z.y.H z.y.H z.y.H) z.answers
abbrev transcript : z.Program := z.y.C.transcript z.y.r z.y.M
abbrev tests (q : z.Program) := q.requests z.value
abbrev raw (q : z.Program) := q.run z.value
abbrev output (q : z.Program) := GI.RAM.ShortRead.Pullback.reply z.y.H.subtype (z.raw q)
abbrev response := GI.RAM.ShortRead.Pullback.reply z.y.H.subtype (z.y.C.packed (z.raw z.transcript))

theorem actual : z.t.body.run h.f = z.raw z.transcript := by
  unfold Stages.Plan.body
  erw [GI.Query.run_substitute]
  rfl

end Visit

end GI.LogSquared.Wide.Wire.Payload.Panel
end
