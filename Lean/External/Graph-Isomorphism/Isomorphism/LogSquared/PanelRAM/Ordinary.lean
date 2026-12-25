module

public import Isomorphism.LogSquared.PanelRAM.Visit

@[expose] public section

/-! # Record the real parent executions before filtering and packing -/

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

theorem ordinary (u : Test z.y.H) :
    ∃ l, z.Traced (.ordinary u) l ∧
      Ordinary z.y.setting h.x.hd z.y.mask u l (z.value (.ordinary u)) := by
  let j := z.y.setting.job h.x.hd z.y.mask u
  have edge := z.y.cut.account z.y.B z.y.data.generated z.y.gamma u z.y.L z.y.geometry
    z.y.hw rfl z.y.moves z.y.uniform main.factors main.outer_estimates z.y.adm z.y.pos
    (A := Track.weight h.x.d e)
  have hc := z.y.cut.job_compact z.y.B z.y.data.generated z.y.gamma u
  have he := z.y.cut.frame_exact z.y.B z.y.data.generated z.y.gamma u z.y.L z.y.geometry
  let m := Stages.Return.descend main hc h.U.reserve z.y.go z.y.reach z.y.label he edge.2 h.x.hd z.a
  obtain ⟨l,hr,ho⟩ := h.descent main hc z.y.reach z.y.label he edge.2 z.a
  let b := m.body.bind fun t => GI.Query.charge h.fee (.done (j.recover t))
  let a := b.bind fun t => GI.Query.charge h.fee (.done (z.y.C.packed t))
  refine ⟨l,?_,b.run h.f,⟨m.body.run h.f,ho,?_⟩,?_⟩
  · change Local.Record h.W h.P h.f z.y.node (m.visits h.f) (a.requests h.f) l
    unfold a b
    simp only [GI.Query.requests_bind,GI.Query.requests,List.append_nil]
    exact hr
  · unfold b
    simp only [GI.Query.run_bind,GI.Query.run]
    rfl
  · change a.run h.f = _
    unfold a
    simp only [GI.Query.run_bind,GI.Query.run]
    rfl

end Visit

end GI.LogSquared.Wide.Wire.Payload.Panel
end
