module

public import Isomorphism.LogSquared.SyncRAM.Choice

@[expose] public section

/-! # The final center test has one fully recorded child -/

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

def Central (p : u.Pair) (l : Script) (ans : Option u.Pair) : Prop :=
  ∃ r, Panel.Frame.Answers (u.t.job h.x.hd u.y.masked p) l r ∧
    ans = r.map (GeneratorCoset.project u.t.read)

theorem centers_call (p : u.Pair) :
    ∃ l, u.records (.centers p) l ∧ u.Central p l (u.value (.centers p)) := by
  let t := u.t
  let j := t.job h.x.hd u.y.masked p
  have edge := (t.account h.x.hd u.y.masked p u.y.hw main.factors
    u.y.adm (k := 0)).2
  have step := enlarge_edge edge (b := Track.weight h.x.d e)
    (by rw [Mixed.factor,pow_zero]; unfold Track.weight; exact Nat.one_le_pow _ _ (by omega))
  have hc := j.cut.job_compact j.B j.gen j.gamma j.z
  have he := j.cut.frame_exact j.B j.gen j.gamma j.z j.L j.geometry
  let m := Stages.Return.descend main hc h.U.reserve u.y.go u.y.reach u.y.label he step h.x.hd u.b.a
  obtain ⟨l,hr,ho⟩ := h.descent main hc u.y.reach u.y.label he step u.b.a
  let b := m.body.bind fun a => GI.Query.charge h.fee (.done (j.recover a))
  let a := b.bind fun v => GI.Query.charge h.fee (.done (v.map (GeneratorCoset.project t.read)))
  refine ⟨l,?_,b.run h.f,⟨m.body.run h.f,ho,?_⟩,?_⟩
  · dsimp only [records,Local.Reports,Local.Capture,piece,handlers,Scene.plan,Synchronized.plan]
    unfold Stages.centerPart
    erw [dite_eq_left u.hs]
    change Local.Record h.W h.P h.f u.y.node (m.visits h.f) (a.requests h.f) l
    erw [same_requests h.f b (fun v => v.map (GeneratorCoset.project t.read)) h.fee,
      same_requests h.f m.body j.recover h.fee]
    exact hr
  · exact same_run h.f m.body j.recover h.fee
  dsimp only [value,piece,handlers,Scene.plan,Synchronized.plan]
  unfold Stages.centerPart
  erw [dite_eq_left u.hs]
  change a.run h.f = _
  exact same_run h.f b (fun v => v.map (GeneratorCoset.project t.read)) h.fee

end Choice

end GI.LogSquared.Wide.Wire.Payload.Joint
end
