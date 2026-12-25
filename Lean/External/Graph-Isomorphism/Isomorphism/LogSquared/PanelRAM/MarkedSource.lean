module

public import Isomorphism.LogSquared.PanelRAM.Source

@[expose] public section

/-! # The moving short presentation is read from its own basis -/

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
variable (v : Active.Packet h.x.F e h.x.hd)

set_option maxHeartbeats 1600000 in
theorem marked_source : (marked v).Source := by
  let q := v.item.task
  let F := v.frame
  let w := v.seed
  let s := asMembers (q.Γ F) (q.gamma F) rfl
  let place := (Active.shortMap v.item w v.mark).rangeRestrict.comp (q.orbitRows F w).separately
  refine ⟨mask_spec (marked v) s place rfl ?_ ?_ ?_,v.numbered.generated,
    (q.top F).range.subtype_injective⟩
  · simp only [s,asMembers,List.length_map,List.length_attach]
    rfl
  · dsimp only [VectorEntry.Carrier.marked,Jobs.ChartRAM.Query.ofChart,Active.presentation,Active.roots]
    simp only [Projection.Rows.insertAll,units,List.map_flatMap,List.map_map]
    rfl
  · rfl

end GI.LogSquared.Wide.Wire.Payload.Panel
end
