module

public import Isomorphism.LogSquared.RecoveryRAM.Outer

@[expose] public section

/-! # Recovering the visible chief computation from the projected input -/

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

structure Linked (Γ : Formula.Context α) (z : α → ProjectedPlay.Route)
    (a : ∀ i, Link (z i)) : Prop where
  data : Affine.Data Γ (M := fun i => (z i).N) (fun i => (z i).T.action) (fun i => (z i).x)
  degree : Num Γ (fun i => (z i).port.d)
  scale : Num Γ (fun i => (Scales.mk (z i).port.d).P)
  size : Num Γ (fun i => Equations.rowsBound (z i).port.j (z i).e)
  valid : ∀ i, (z i).Valid
  tables : Sweep.TablesPlay Γ (fun i => (z i).port)
  layout : GI.Quartic.OrdinaryRAM.TableLocal.Given Γ (fun i => (z i).T) (fun i => (z i).split)
  seen : ∀ i, (z i).Exchanges
  outerLayout : GI.Quartic.OrdinaryRAM.TableLocal.Given Γ
    (fun i => (a i).board.T) (fun i => (a i).outerSplit)
  outerSeen : ∀ i, (a i).board.Exchanges
  innerLayout : GI.Quartic.OrdinaryRAM.TableLocal.Given Γ
    (fun i => (a i).leaf.T) (fun i => (a i).innerSplit)
  innerSeen : ∀ i, (a i).leaf.Exchanges
  same : ∀ i, (a i).Matches

namespace Linked
variable {z : α → ProjectedPlay.Route} {a : ∀ i, Link (z i)} (h : Linked Γ z a)
include h

theorem last : Affine.Principal.Recorded Γ (M := fun i => (z i).N)
    (fun i => (z i).T.action) (fun i => (a i).L.last) :=
  recorded h.data (fun i => (z i).view) (fun i => (z i).simple) (fun i => (a i).hp)

theorem machine : Machine Γ (fun i => (a i).leaf) where
  shown := ⟨h.degree,h.scale,h.size,h.last.child,
    series h.data (fun i => (z i).view) (fun i => (z i).simple) (fun i => (a i).hp)⟩
  tables := h.tables
  layout := h.innerLayout
  seen := h.innerSeen
  valid := h.valid

end Linked

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
