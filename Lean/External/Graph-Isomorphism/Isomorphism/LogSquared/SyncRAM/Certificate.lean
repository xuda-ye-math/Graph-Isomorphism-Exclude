module

public import Isomorphism.LogSquared.SyncRAM.Schedule

@[expose] public section

/-! # Each restored comparison fits exactly one of the three chart cases -/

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

variable {h : Host e} {main : GI.CFSG}
namespace Choice
variable (u : Choice h main)

theorem returns (s : u.Schedule) : u.y.returns main u.b s.script u.packed := by
  unfold Scene.returns Scene.observed Scene.program Synchronized.casesOfChart
  dsimp only
  erw [dite_eq_right u.hn,dite_eq_left u.hs]
  let p := u.handlers.body.bind fun a => GI.Query.done (u.y.finish (u.y.C.packed a))
  change Local.Record h.W h.P h.f u.y.node (u.handlers.visits h.f) (p.requests h.f) s.script ∧
    p.run h.f = _
  unfold p
  erw [GI.Query.requests_bind,GI.Query.requests,List.append_nil,
    GI.Query.run_bind,GI.Query.run,u.actual]
  exact ⟨s.captured,rfl⟩

end Choice

namespace Scene
variable (y : Scene h) (main : GI.CFSG) (b : Budget h)

abbrev select (hn : ¬ y.x.blank) (hs : y.C.selected = true) : Choice h main :=
  ⟨y,b,hn,hs⟩

open _root_.Classical in
def Certificate (l : Script) (z : y.result) : Prop :=
  if hb : y.x.blank then Basic.EmptyAnswer y.x hb l z
  else if hs : y.C.selected = true then
    ∃ s : (y.select main b hb hs).Schedule, l = s.script ∧ z = (y.select main b hb hs).packed
  else Basic.DirectAnswer y.x hb l z

theorem recorded :
    ∃ l z, y.returns main b l z ∧ y.Certificate main b l z := by
  by_cases hb : y.x.blank
  · obtain ⟨l,z,hr,ok⟩ := y.blank main b hb
    exact ⟨l,z,hr,by unfold Certificate; erw [dite_eq_left hb]; exact ok⟩
  by_cases hs : y.C.selected = true
  · let u := y.select main b hb hs
    obtain ⟨s⟩ := u.scheduled
    refine ⟨s.script,u.packed,u.returns s,?_⟩
    unfold Certificate
    erw [dite_eq_right hb,dite_eq_left hs]
    exact ⟨s,rfl,rfl⟩
  obtain ⟨l,z,hr,ok⟩ := y.direct main b hb hs
  refine ⟨l,z,hr,?_⟩
  unfold Certificate
  erw [dite_eq_right hb,dite_eq_right hs]
  exact ok

end Scene

end GI.LogSquared.Wide.Wire.Payload.Joint
end
