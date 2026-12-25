module

public import Isomorphism.LogSquared.PanelRAM.Source

@[expose] public section

/-! # The principal chart uses the original row and patch order -/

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

open GI.Faithful.Ordinary.Elementary GI.Abelian.Types
open GI.Abelian.Types.Masking GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Types
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable (h : Host e)
variable (v : Wide.Principal.Packet h.x.F e h.x.hd)
    (b : GI.Tables.Answer (v.item.task.Γ v.frame))
    (y : v.item.task.PrincipalRequest v.frame v.item.inside v.live)

theorem principal_source : (principal v b y).Source := by
  let q := v.item.task
  let F := v.frame
  let u := v.item.inside
  let a := v.live
  let s := asMembers (q.Γ F) (q.gamma F) rfl
  let place := (q.principalChart F u a).map.rangeRestrict.comp
    ((q.orbitProjection F).separately q.leaf.frame.action)
  refine ⟨mask_spec (principal v b y) s place ?_ ?_ ?_ ?_,q.principal_generated F u a,(q.top F).range.subtype_injective⟩
  · rfl
  · simp only [s,asMembers,List.length_map,List.length_attach]
    rfl
  · dsimp only [VectorEntry.Carrier.principal,Jobs.ChartRAM.Query.ofChart,Task.principalDirect,directChart,directRoots]
    simp only [Projection.patchesOf,units,List.map_flatMap,List.map_map]
    rfl
  · dsimp only [VectorEntry.Carrier.principal,Jobs.ChartRAM.Query.ofChart,Task.principalDirect,directChart,Projection.clip,Masking.restrict]
    rfl


open GI.Faithful.Layer

end GI.LogSquared.Wide.Wire.Payload.Panel
end
