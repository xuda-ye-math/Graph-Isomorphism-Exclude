module

public import Isomorphism.LogSquared.ProjectedRAM.Pair

@[expose] public section

/-! # Indexing the exact batch and validating its comparison table -/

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
open GI.RAM.Quartic

namespace Route
variable (z : Route)

variable (main : GI.CFSG) (w : z.x.Seed)

abbrev Index := ((z.source w).orbit main).Index
abbrev rows := (z.source w).rows main
abbrev test (a b : z.Index main w) := Equations.test (z.rows main w) z.B (a,b)
abbrev batch := Equations.batch (z.rows main w) z.B
abbrev grid := Equations.grid (z.port.output (z.batch main w))

theorem log_batch :
    z.port.log (z.batch main w) =
      (Equations.pairs ((z.source w).orbit main).points.length).flatMap
        (fun y => z.port.log (z.test main w y.1 y.2)) := by
  unfold Sweep.Port.log events batch Equations.batch
  erw [GI.Tables.Collect.requests,List.flatMap_assoc]

theorem value (a b : z.Index main w) :
    z.grid main w a b = (z.port.output (z.test main w a b)).data := by
  have hp : (a,b) ∈ Equations.pairs ((z.source w).orbit main).points.length :=
    List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
  unfold grid Equations.grid Sweep.Port.output batch Equations.batch
  erw [GI.Tables.Collect.at_index _ _ _ _ hp]

theorem accepted (hv : z.Valid) :
    Equations.accepted (z.rows main w) z.T (z.grid main w) = true :=
  Equations.accepts _ _ _ (Equations.accurate _ _ _ (fun q _ => hv q))

abbrev table (hv : z.Valid) :=
  Equations.table (z.rows main w) z.T (z.grid main w) (z.accepted main w hv)

end Route

end GI.LogSquared.Wide.Wire.ProjectedPlay
end
