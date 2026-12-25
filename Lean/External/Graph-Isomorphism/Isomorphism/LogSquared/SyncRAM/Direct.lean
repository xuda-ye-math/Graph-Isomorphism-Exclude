module

public import Isomorphism.LogSquared.SyncRAM.Steps

@[expose] public section

/-! # A nonempty unselected roster makes one direct call -/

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

variable {h : Host e}
namespace Scene
variable (y : Scene h)
variable (main : GI.CFSG) (b : Budget h)

theorem direct (hn : ¬ y.x.blank) (hs : y.C.selected ≠ true) :
    ∃ l z, y.returns main b l z ∧ Basic.DirectAnswer y.x hn l z := by
  let j := y.x.direct hn
  have he := j.cut.frame_exact j.B j.gen j.gamma j.z j.L j.geometry
  have hc := j.cut.job_compact j.B j.gen j.gamma j.z
  have edge := y.valid.cheapAccount y.B y.gen y.gamma y.x.z y.L (y.data hn) y.hw
    (y.valid.inexpensive main.factors y.adm hs) (A := Track.weight h.x.d e)
  let m := Stages.Return.descend main hc h.U.reserve y.go y.reach y.label he edge.2 h.x.hd b.a
  obtain ⟨l,hr,ho⟩ := h.descent main hc y.reach y.label he edge.2 b.a
  let q := m.body.bind fun t => GI.Query.charge h.fee (.done (j.recover t))
  let p := q.bind fun t => GI.Query.charge h.fee (.done (y.finish (y.C.packed t)))
  refine ⟨l,_,?_,_,⟨m.body.run h.f,ho,rfl⟩,rfl⟩
  unfold returns observed program Synchronized.casesOfChart
  dsimp only
  erw [dite_eq_right hn,dite_eq_right hs]
  change Local.Record h.W h.P h.f y.node (m.visits h.f) (p.requests h.f) l ∧
    p.run h.f = _
  constructor
  · erw [same_requests h.f q (fun t => y.finish (y.C.packed t)) h.fee,
      same_requests h.f m.body j.recover h.fee]
    exact hr
  erw [same_run h.f q (fun t => y.finish (y.C.packed t)) h.fee,
    same_run h.f m.body j.recover h.fee]
  rfl

end Scene

end GI.LogSquared.Wide.Wire.Payload.Joint
end
