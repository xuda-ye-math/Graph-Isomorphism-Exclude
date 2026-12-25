module

public import Isomorphism.LogSquared.PayloadRAM.Host
public import Isomorphism.LogSquared.LocalRAM.Chain
public import Isomorphism.LogSquared.LocalRAM.Upper

@[expose] public section

/-! # Each ordinary descent records exactly one external or recursive call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload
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

open GI.Quartic.OrdinaryRAM (visiblePacket)
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.Quartic.Large.Linear.Engine GI.Faithful.Layer

theorem resume (v : α → StageInput)
    (deg : Num Γ (fun i => (v i).d)) (sc : Num Γ (fun i => (Scales.mk (v i).d).P))
    (hm : Num Γ (fun i => (v i).m)) (hw : Word Γ (fun i => visiblePacket (v i).F))
    (a : ∀ i, (v i).j.Reply) (s : α → Script) (ok : ∀ i, Exit.Matches (v i) (a i) (s i)) :
    Plays Γ s (fun i => (v i).j.encodeReply (a i)) := by
  obtain ⟨data,top⟩ := ChildTop.parse (x := v) deg (hm.put.append hw)
  exact Exit.play (Scan.given _ deg data.payload sc) data top a s ok

open GI.Faithful.Ordinary.Frame.Mixed Stages.Return

namespace Host
variable (host : Host e) {v : Internal host.x.d} {H : Frame v}
    (main : GI.CFSG) (hc : v.Compact)
    {s : Mixed.State} {node : host.tree.Node} (reach : Track.Reaches host.x.F e s)
    (hl : host.tree.label node = s.label)
    (he : H.Exact) (edge : Mixed.Edge host.x.d (Track.weight host.x.d e) s (ordinary H))
    (a : ℕ)

theorem descent :
    let D := Stages.Return.descend main hc host.U.reserve (host.P.recall node) reach hl he edge host.x.hd a
    ∃ l, Local.Reports host.W host.P host.f D l ∧
      Exit.Matches (Job.childInput (x := host.x) H he) (D.body.run host.f) l := by
  let r := Stages.Return.space main (.extend reach edge) hc host.U.reserve
  have hr := Local.Reports.zero (W := host.W) (P := host.P) (f := host.f) (B := host.tree)
    (x := node) H r host.x.hd a (Stages.Return.port hc reach hl he edge)
  dsimp only [Stages.Return.descend]
  refine ⟨_,hr.price _ _,?_⟩
  dsimp only [Fragment.price]
  unfold Exit.Matches Zero.choose
  by_cases hz : H.taskMass = 0
  · rw [dite_eq_left hz,dite_eq_left hz,ite_eq_left hz]
    let q := Zero.packet H host.x.hd hz r host.w
    exact ⟨host.f q,host.valid q,rfl,rfl⟩
  · rw [dite_eq_right hz,dite_eq_right hz,ite_eq_right hz]
    simp only [Wide.direct,Query.run_bind,Query.run]
    rfl

end Host

end GI.LogSquared.Wide.Wire.Payload
end
