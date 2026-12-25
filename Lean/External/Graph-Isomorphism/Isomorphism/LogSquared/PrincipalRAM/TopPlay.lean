module

public import Isomorphism.LogSquared.PrincipalRAM.Delivery

@[expose] public section

/-! # Replaying a checked principal table in the inherited context -/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers

namespace Source

variable (s : Source) (w : s.Grid) (hv : s.Valid w)

theorem top_fits (hs : s.Short w) : s.TopFits (s.table w hv) :=
  s.task.permit_table s.x.F s.x.ht (s.table w hv) <|
    checked_short s.N s.gamma s.task.leaf.simple s.task.leaf.positive s.quotient s.presentation
      w hs _ (s.checked_eq w hv)

end Source

namespace Cells

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Cells Γ u w)

include h


theorem playTop (a : ∀ i, Delivery (u i))
    (good : GI.LogSquared.Wide.Wire.Sweep.TablesPlay Γ (fun i => (a i).port))
    (hv : ∀ i, (u i).Valid (w i)) (hs : ∀ i, (u i).Short (w i)) :
    Plays Γ (fun i => (a i).path ((u i).topMark ((u i).table (w i) (hv i))))
      (fun i => Jobs.response (u i).readout ((a i).top ((u i).table (w i) (hv i)))) := by
  have hp := fun i => (u i).top_fits (w i) (hv i) (hs i)
  exact GI.LogSquared.Wide.Wire.LinearPlay.play good
    (fun i => (a i).table _ (hp i)) h.fields.degree h.fields.sourceColumn (h.checkedPacket hv)

end Cells

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

