module

public import Isomorphism.LogSquared.SyncRAM.Program

@[expose] public section

/-! # An empty roster still produces a charged ordinary frame -/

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

namespace Basic
variable (x : Jobs.AttachRAM.Trial)

abbrev erased (hb : x.blank) : StageInput :=
  ⟨x.d,x.hd,x.j hb,x.F hb,(x.erased hb).frame_exact x.B x.gen x.gamma x.z x.C.erasedLayout
    (x.eraseGeometry hb),x.measure⟩

def EmptyAnswer (hb : x.blank) (l : Script) (z : GI.Tables.Answer x.H) :=
  ∃ a : (x.j hb).Reply, Exit.Matches (erased x hb) a l ∧ z = x.C.packed (x.recovered a)

def DirectAnswer (hn : ¬ x.blank) (l : Script) (z : GI.Tables.Answer x.H) :=
  ∃ r, Panel.Frame.Answers (x.direct hn) l r ∧ z = x.C.packed r

end Basic

variable {h : Host e}
namespace Scene
variable (y : Scene h)
variable (main : GI.CFSG) (b : Budget h)

abbrev returns (l : Script) (z : y.result) :=
  y.observed main b l ∧ (y.program main b).body.run h.f = y.finish z

theorem blank (hb : y.x.blank) :
    ∃ l z, y.returns main b l z ∧ Basic.EmptyAnswer y.x hb l z := by
  have he := (y.x.erased hb).frame_exact y.B y.gen y.gamma y.x.z y.C.erasedLayout
    (y.x.eraseGeometry hb)
  have hc := (y.x.erased hb).job_compact y.B y.gen y.gamma y.x.z
  have edge := y.valid.trivialAccount y.B y.gen y.gamma y.x.z y.action y.degree
    (y.valid.blank_iff.mp hb) (v := y.v) (w := y.w) (A := Track.weight h.x.d e)
  let m := Stages.Return.descend main hc h.U.reserve y.go y.reach y.label he edge.2 h.x.hd b.a
  obtain ⟨l,hr,ho⟩ := h.descent main hc y.reach y.label he edge.2 b.a
  let q := m.body.bind fun t => GI.Query.charge h.fee (.done (y.x.recovered t))
  let p := q.bind fun t => GI.Query.charge h.fee (.done (y.finish (y.C.packed t)))
  refine ⟨l,_,?_,m.body.run h.f,ho,rfl⟩
  unfold returns observed program Synchronized.casesOfChart
  dsimp only
  erw [dite_eq_left hb]
  change Local.Record h.W h.P h.f y.node (m.visits h.f) (p.requests h.f) l ∧
    p.run h.f = _
  unfold p q
  simp only [GI.Query.run_bind,GI.Query.run,GI.Query.requests_bind,GI.Query.requests,List.append_nil]
  exact ⟨hr,rfl⟩

end Scene

end GI.LogSquared.Wide.Wire.Payload.Joint
end
