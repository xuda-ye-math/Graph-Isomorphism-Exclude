module

public import Isomorphism.LogSquared.DigitRAM.Played
public import Isomorphism.LogSquared.AffineRAM.Budget

@[expose] public section

/-! # Cost of the complete cyclic sweep -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

open GI.RAM.ShortRead
open GI.Faithful.Window
open GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear
open GI.RAM.First.Quartic.LabelScheme

open GI.RAM.QuarticProjection.Cyclic (pairs)
namespace Run
variable {d : ℕ} (K : Cyclic.Block) (t : TopQuestion d) {b : t.plain.Reply}
    (h : t.plain.Exact b)

open GI.LogSquared.ProjectionRAM.ModuleStep
theorem priced {D N a f l : ℕ} (hd : d ≤ GI.LogSquared.Listed.limit D N l)
    (hs : t.J.degree ≤ LogSquaredBudget a f N D) :
    ModuleStep.Budget K l a f D N (log K t h) := by
  apply Budget.many (a := 0) (b := 0) (e := a) (f := f) (List.finRange t.J.degree)
    (fun i => turn K t h i.val) (by rw [List.length_finRange]; exact hs)
  intro i _
  unfold turn Station.log
  split
  · exact Budget.empty
  · exact Budget.charge _ hd

end Run

end GI.LogSquared.DigitRAM
end
