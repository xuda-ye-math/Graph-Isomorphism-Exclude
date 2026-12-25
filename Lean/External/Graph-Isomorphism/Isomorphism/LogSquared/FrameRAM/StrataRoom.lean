module

public import Isomorphism.LogSquared.FrameRAM.StrataHost
public import Isomorphism.LogSquared.FrameRAM.RegularReady

@[expose] public section

/-! # A deletion-stable host for the complete passive list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic

namespace Stacked
variable (b : Stacked)

def panel : Node where
  p := b.p
  Y := Fin b.back.degree
  z := b.z
  v := b.job
  B := b.bases
  degree := b.front.degree
  act := b.front.action.comp b.job.q.incl
  faithful := b.front.faithful.comp b.job.q.injective

abbrev model : b.panel.Model := Numbered.model b.panel b.front

def room : Model.Room b.model where
  host := host b.back b.job.P.T
  contains g := ⟨Subgroup.mem_top _,b.compatible g⟩
  closed _ _ h := ⟨Subgroup.mem_top _,h.2⟩
  solve u hu hs := solve b.back b.front u (decode b.back u hs) hu (sync_decode b.back u hs)

variable {α : Type} {Γ : Formula.Context α} (p : α → Stacked)
set_option maxHeartbeats 550000 in
theorem ready (hd : RegularOrder.Read Γ (fun i => (p i).back))
    (ha : RegularOrder.Read Γ (fun i => (p i).front)) :
    Model.Ready Γ (a := fun i => (p i).panel) (p := fun i => (p i).model)
      (fun i => (p i).room) := by
  intro β Δ e inc J _ u hu sub
  exact service (S := J) (I := fun i => (p (e i)).job.P.I) (J := fun i => (p (e i)).J)
    (T := fun i => (p (e i)).job.P.T) (U := fun i => (p (e i)).U)
    (d := fun i => (p (e i)).back) (a := fun i => (p (e i)).front)
    (hd.pull inc) (ha.pull inc) u (fun i => decode (p (e i)).back (u i) (sub i))
    (fun i => sync_decode (p (e i)).back (u i) (sub i))
    (fun i => (p (e i)).sorted) hu

end Stacked

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
