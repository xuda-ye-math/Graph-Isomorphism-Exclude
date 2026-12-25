module

public import Isomorphism.LogSquared.ProjectedRAM.Stage

@[expose] public section

/-! # Local inputs and contracts for the shared projected solver -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ProjectedPlay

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


namespace Route
variable (z : Route)

def Valid := ∀ q, Wide.valid q (z.port.f q)

def Exchanges := ∀ (I : GI.Tables.Input z.N.G)
    (hi : I.measure z.T ≤ Equations.rowsBound z.port.j z.e ^ 14),
  ∃ (bound : I.measure z.T ≤ z.port.N)
    (margin : Labels.Margin z.split z.port.F z.port.c z.port.w z.port.u z.port.N),
    (z.A I hi).body = (z.port.tables z.split I bound margin).body

abbrev row := GI.RAM.Quartic.Elimination.row z.N.coords.tests

end Route

abbrev Pairs (Γ : Formula.Context α) (z : α → Route) := Runs Γ (fun i => (z i).stage)

structure Visible (Γ : Formula.Context α) (z : α → Route) : Prop where
  data : Affine.Data Γ (M := fun i => (z i).N) (fun i => (z i).T.action) (fun i => (z i).x)
  degree : Num Γ (fun i => (z i).port.d)
  scale : Num Γ (fun i => (Scales.mk (z i).port.d).P)
  valid : ∀ i, (z i).Valid
  tables : Sweep.TablesPlay Γ (fun i => (z i).port)
  layout : GI.Quartic.OrdinaryRAM.TableLocal.Given Γ (fun i => (z i).T) (fun i => (z i).split)
  seen : ∀ i, (z i).Exchanges
  pairs : Pairs Γ z

namespace Visible
variable {z : α → Route} (h : Visible Γ z)
include h

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (inc : Inclusion Γ Δ e) :
    Visible Δ (fun i => z (e i)) where
  data := h.data.pull e inc.port inc.value
  degree := h.degree.pull e inc.port inc.value
  scale := h.scale.pull e inc.port inc.value
  valid i := h.valid (e i)
  tables := Sweep.TablesPlay.pull (Γ := Γ) (x := fun i => (z i).port) h.tables e inc
  layout := h.layout.pull e inc.port inc.value
  seen i := h.seen (e i)
  pairs := fun f r => h.pairs (e ∘ f)
    ⟨r.port ∘ inc.port,fun j i => (r.value _ _).trans (inc.value j (f i))⟩

end Visible

end GI.LogSquared.Wide.Wire.ProjectedPlay
end
