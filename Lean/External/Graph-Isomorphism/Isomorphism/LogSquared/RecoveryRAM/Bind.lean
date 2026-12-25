module

public import Isomorphism.LogSquared.RecoveryRAM.Common
public import Isomorphism.LogSquared.RecoveryRAM.Finish

@[expose] public section

/-! # A uniform route through three table calls from a single readable input -/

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

structure Attached (side : Side) (z : ProjectedPlay.Route) (a : Link z) : Prop where
  root : z.split = side.split z.T (Focused.Early.letters z.port.F)
  outer : a.outerSplit = side.split a.board.T (Focused.Early.letters z.port.F)
  inner : a.innerSplit = side.split a.leaf.T (Focused.Early.letters z.port.F)
  rootSeen : z.Exchanges
  outerSeen : a.board.Exchanges
  innerSeen : a.leaf.Exchanges
  same : a.Matches

structure Start (Γ : Formula.Context α) (z : α → ProjectedPlay.Route) : Prop where
  data : Affine.Data Γ (M := fun i => (z i).N) (fun i => (z i).T.action) (fun i => (z i).x)
  degree : Num Γ (fun i => (z i).port.d)
  scale : Num Γ (fun i => (Scales.mk (z i).port.d).P)
  size : Num Γ (fun i => Equations.rowsBound (z i).port.j (z i).e)
  valid : ∀ i, (z i).Valid
  tables : Sweep.TablesPlay Γ (fun i => (z i).port)

namespace Start
variable {z : α → ProjectedPlay.Route} (h : Start Γ z)
    (side : Side) (a : ∀ i, Link (z i)) (ok : ∀ i, Attached side (z i) (a i))
include h ok

theorem linked : Linked Γ z a where
  data := h.data
  degree := h.degree
  scale := h.scale
  size := h.size
  valid := h.valid
  tables := h.tables
  layout := side.ready (fun i => (z i).T) _ (fun i => Focused.Early.letters (z i).port.F)
    (fun i => (ok i).root) h.data.degree (Word.congr h.data.perms fun i => by simp only [(z i).gens])
  seen i := (ok i).rootSeen
  outerLayout := side.available h.data (fun i => (z i).view) (fun i => (z i).T.classBound)
    _ (fun i => Focused.Early.letters (z i).port.F) (fun i => (ok i).outer)
  outerSeen i := (ok i).outerSeen
  innerLayout := side.available (recorded h.data (fun i => (z i).view)
    (fun i => (z i).simple) (fun i => (a i).hp)).child (fun i => (a i).leaf.view)
    (fun i => (a i).leaf.hg) _ (fun i => Focused.Early.letters (z i).port.F) (fun i => (ok i).inner)
  innerSeen i := (ok i).innerSeen
  same i := (ok i).same

end Start

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
