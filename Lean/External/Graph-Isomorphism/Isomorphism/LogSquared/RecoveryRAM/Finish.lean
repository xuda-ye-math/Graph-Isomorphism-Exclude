module

public import Isomorphism.LogSquared.RecoveryRAM.Copy

@[expose] public section

/-! # Completing the projected computation after subgroup recovery -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

namespace Linked
variable {z : α → ProjectedPlay.Route} {a : ∀ i, Link (z i)} (h : Linked Γ z a)
include h

variable (render : Renders)
include render

set_option maxHeartbeats 25000 in
theorem pairs : Pairs Γ z :=
  copied (z := fun i => (z i).stage) (b := fun i => (a i).board.parent)
    (h.known render).runs (fun i => Link.copy (h.same i))

theorem visible : Visible Γ z :=
  ⟨h.data,h.degree,h.scale,h.valid,h.tables,h.layout,h.seen,h.pairs render⟩

theorem solve (main : GI.CFSG) :
    Plays Γ (fun i => (z i).port.log ((z i).solve main))
      (fun i => (z i).reply ((z i).port.output ((z i).solve main))) :=
  (h.visible render).solve main

end Linked


end GI.LogSquared.Wide.Wire.RecoveryPlay
end
