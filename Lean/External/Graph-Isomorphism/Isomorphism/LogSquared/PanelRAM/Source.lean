module

public import Isomorphism.LogSquared.PanelRAM.Location
public import Isomorphism.LogSquared.CarrierRAM.Charts
public import Isomorphism.LogSquared.GuardRAM.Mask

@[expose] public section

/-! # The original row order and masks persist in shortened charts -/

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

theorem mask_spec (q : Jobs.ChartRAM.Query) {G : Type} [Group G] (s : List G)
    (place : (q.I → G) →* q.H) (ho : q.C.view.points = List.finRange q.n)
    (hc : q.copies = s.length)
    (hr : q.C.roots = (units q.C.rows s).map place)
    (h : q.C.clip = clip q.C.view.ρ (List.finRange q.n) place q.C.rows s) : q.MaskSpec where
  order := ho
  roots := by rw [hr,List.length_map,units_length,hc]
  clip b x := by rw [h,clip,ho,mask_pairs,Jobs.ChartRAM.Query.masks,hc,hr]

end GI.LogSquared.Wide.Wire.Payload.Panel
end
