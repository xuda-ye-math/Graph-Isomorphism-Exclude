module

public import Isomorphism.LogSquared.PanelRAM.Visit

@[expose] public section

/-! # The paired center call uses the same ordinary return channel -/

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

variable {h : Host e} {main : GI.CFSG}
namespace Visit
variable (z : Visit h main)


private theorem same_requests {I A B : Type} {Y : I → Type} (f : ∀ i, Y i)
    (m : GI.Query Y A) (g : A → B) (k : ℕ) :
    (m.bind (fun a => GI.Query.charge k (.done (g a)))).requests f = m.requests f := by
  simp only [GI.Query.requests_bind,GI.Query.requests,List.append_nil]

private theorem same_run {I A B : Type} {Y : I → Type} (f : ∀ i, Y i)
    (m : GI.Query Y A) (g : A → B) (k : ℕ) :
    (m.bind (fun a => GI.Query.charge k (.done (g a)))).run f = g (m.run f) := by
  simp only [GI.Query.run_bind,GI.Query.run]

theorem centers (hs : z.y.C.selected = true) (p : z.y.Pair) :
    ∃ l, z.Traced (.centers p) l ∧
      Center z.y.setting h.x.hd z.y.mask hs p l (z.value (.centers p)) := by
  let t := z.y.twin hs
  let j := t.job h.x.hd z.y.mask p
  have edge := (t.account h.x.hd z.y.mask p z.y.hw main.factors z.y.adm (k := 0)).2
  have step := enlarge_edge edge (b := Track.weight h.x.d e)
    (by rw [Mixed.factor,pow_zero]; unfold Track.weight; exact Nat.one_le_pow _ _ (by omega))
  have hc := j.cut.job_compact j.B j.gen j.gamma j.z
  have he := j.cut.frame_exact j.B j.gen j.gamma j.z j.L j.geometry
  let m := Stages.Return.descend main hc h.U.reserve z.y.go z.y.reach z.y.label he step h.x.hd z.a
  obtain ⟨l,hr,ho⟩ := h.descent main hc z.y.reach z.y.label he step z.a
  let b := m.body.bind fun a => GI.Query.charge h.fee (.done (j.recover a))
  let a := b.bind fun v => GI.Query.charge h.fee (.done (v.map (GeneratorCoset.project t.read)))
  refine ⟨l,?_,b.run h.f,⟨m.body.run h.f,ho,?_⟩,?_⟩
  · dsimp only [Traced,Local.Reports,Local.Capture,Visit.t,Stages.continueChart,Stages.assemble]
    unfold Stages.centerPart
    rw [dite_eq_left hs]
    change Local.Record h.W h.P h.f z.y.node (m.visits h.f) (a.requests h.f) l
    erw [same_requests h.f b (fun v => v.map (GeneratorCoset.project t.read)) h.fee,
      same_requests h.f m.body j.recover h.fee]
    exact hr
  · exact same_run h.f m.body j.recover h.fee
  · dsimp only [value,Visit.t,Stages.continueChart,Stages.assemble]
    unfold Stages.centerPart
    rw [dite_eq_left hs]
    change a.run h.f = _
    exact same_run h.f b (fun v => v.map (GeneratorCoset.project t.read)) h.fee

end Visit

end GI.LogSquared.Wide.Wire.Payload.Panel
end
